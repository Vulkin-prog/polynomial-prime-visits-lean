module

public import PolynomialVisits.WeightedVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for arbitrary targets and signed deterministic weights -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {q T : ℕ} {t g : Fin q → ℕ} {Y : ℕ → Ω → E}
    {k : ℕ → E} {w : ℕ → ℝ} {K R : ℝ} {d : ℕ}

theorem power_by_distinct {s : Finset ℕ} {x : ℕ → ℝ} (q : ℕ)
    (hp : ∀ i ∈ s, 0 ≤ x i) (hb : ∀ i ∈ s, x i ≤ R) (hR : 0 ≤ R) :
    (∑ i ∈ s, x i) ^ q ≤ (2*q*R:ℝ)^q + 2^q * distinctTotal s q x := by
  let L := ∑ i ∈ s, x i
  have hL : 0 ≤ L := sum_nonneg hp
  rcases le_total L (2*q*R) with hi|hi
  · have h0 : 0 ≤ distinctTotal s q x :=
      mul_nonneg (by positivity) (sum_nonneg fun t ht ↦
        prod_nonneg fun j hj ↦ hp j ((mem_powersetCard.mp ht).1 hj))
    exact (pow_le_pow_left₀ hL hi q).trans (le_add_of_nonneg_right (by positivity))
  · have he (m : ℕ) (hm : m ≤ q) : L ^ m ≤ (2:ℝ)^m * distinctTotal s m x := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hm' := Nat.le_of_succ_le hm
        have hn : 2 * m * R ≤ L := (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm') (by norm_num : (0:ℝ) ≤ 2)) hR).trans hi
        have h0 : 0 ≤ distinctTotal s m x :=
          mul_nonneg (by positivity) (sum_nonneg fun t ht ↦
            prod_nonneg fun j hj ↦ hp j ((mem_powersetCard.mp ht).1 hj))
        have hu : L * distinctTotal s m x ≤ 2 * distinctTotal s (m+1) x := by
          have hx := (distinct_step m hp hb).2
          dsimp only [L] at hn ⊢
          linarith [mul_le_mul_of_nonneg_right hn h0]
        rw [pow_succ',pow_succ]
        refine (mul_le_mul_of_nonneg_left (ih hm') hL).trans ?_
        rw [mul_left_comm,mul_assoc]
        exact mul_le_mul_of_nonneg_left hu (by positivity)
    exact (he q le_rfl).trans (le_add_of_nonneg_left (by positivity))

theorem simplex_majorant (q T : ℕ) (f : (Fin q → ℕ) → Fin q → ℝ)
    (a : ℕ → ℝ) (ha : ∀ i ∈ Icc 1 T, 0 ≤ a i)
    (hb : ∀ g ∈ simplex q T, ∀ i, 0 ≤ f g i ∧ f g i ≤ a (g i)) :
    ∑ g ∈ simplex q T, ∏ i, f g i ≤ (∑ j ∈ Icc 1 T, a j)^q := by
  calc
    _ ≤ ∑ g ∈ simplex q T, ∏ i, a (g i) := sum_le_sum fun g hg ↦
      prod_le_prod₀ (fun i _ ↦ (hb g hg i).1) (fun i _ ↦ (hb g hg i).2)
    _ ≤ ∑ g ∈ tuples q (Icc 1 T), ∏ i, a (g i) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g hg _ ↦ ?_
      exact prod_nonneg fun i _ ↦ ha _ (mem_tuples.mp hg i)
    _ = _ := by
      rw [tuples,sum_prod_piFinset _ (fun (_ : Fin q) ↦ a)]
      simp

variable (P : Kernel μ T d Y K)
include P

omit [MeasurableSingletonClass E] in
theorem Kernel.diagram_le (k : ℕ → E) (hw : ∀ j ∈ Icc 1 T, 0 ≤ w j)
    (hb : ∀ j ∈ Icc 1 T, w j ≤ R) (hR : 0 ≤ R) (q : ℕ) :
    diagram μ Y k w q T ≤ (R * K * visitMass d T)^q := by
  rw [visitMass_eq,mul_sum,diagram]
  refine simplex_majorant _ _ _ _ (fun j _ ↦
    mul_nonneg (mul_nonneg hR P.pos.le) (div_nonneg zero_le_one (atomScale_nonneg ..))) ?_
  intro g hg i
  have ht := arrival_mem hg
  obtain ⟨hp,hm⟩ := mem_ordered.mp ht
  have hj : arrival g i ∈ Icc 1 T := mem_Icc.mpr (hp i)
  have he : arrival g i - prior (arrival g) i = g i :=
    congrFun (gaps_arrival g) i
  have hu := P.peak (prior_lt hm (fun j ↦ (hp j).1) i) (hp i).2
    (k (arrival g i) - startAt k (prior (arrival g) i))
  rw [he,mul_comm] at hu
  rw [factorAt]
  refine ⟨mul_nonneg (hw _ hj) (hit_nonneg ..),?_⟩
  rw [← mul_div_assoc,mul_one,mul_div_assoc R]
  exact mul_le_mul (hb _ hj) ((le_div_iff₀ (scale_pos_time ((mem_simplex.mp hg).1 i))).mpr hu)
    (hit_nonneg ..) hR

/-- Uniform in the horizon, the sampling space, the target and the drift. -/
def momentCost (K R : ℝ) (q : ℕ) :=
  (2*q*R:ℝ)^q + 2^q * q.factorial * (R*K)^q

variable [IsProbabilityMeasure μ]

theorem Kernel.moment (ht : 0 < T) (k : ℕ → E)
    (hw : ∀ j ∈ Icc 1 T, 0 ≤ w j) (hb : ∀ j ∈ Icc 1 T, w j ≤ R)
    (hR : 0 ≤ R) (q : ℕ) :
    (∫ ω, countAt Y k w T ω^q ∂μ) ≤ momentCost K R q * (visitMass d T)^q := by
  have hh (ω : Ω) : countAt Y k w T ω^q ≤
      (2*q*R:ℝ)^q + 2^q * allDistinct Y k w q T ω :=
    power_by_distinct (x := fun j ↦ w j * point Y k j ω) q
      (fun j hj ↦ mul_nonneg (hw j hj) (point_nonneg ..))
      (fun j hj ↦ (mul_le_of_le_one_right (hw j hj) (point_le ..)).trans (hb j hj)) hR
  refine (integral_mono (countAt_integrable P.meas k w q)
    ((integrable_const _).add ((distinct_integrable P.meas k w q).const_mul _)) hh).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((distinct_integrable P.meas k w q).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,
    factorial_moment P.meas P.walk,momentCost,add_mul]
  refine add_le_add (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (visitMass_one d ht))) ?_
  rw [← mul_assoc,mul_assoc _ ((R*K)^q),← mul_pow]
  exact mul_le_mul_of_nonneg_left (P.diagram_le k hw hb hR q) (by positivity)

theorem Kernel.abs_moment (ht : 0 < T) (k : ℕ → E)
    (hb : ∀ j ∈ Icc 1 T, |w j| ≤ R) (hR : 0 ≤ R) (q : ℕ) :
    (∫ ω, |countAt Y k w T ω|^q ∂μ) ≤ momentCost K R q * (visitMass d T)^q := by
  have hi : Integrable (fun ω ↦ |countAt Y k w T ω| ^ q) μ := by
    simpa only [abs_pow] using (countAt_integrable (μ := μ) P.meas k w q).abs
  refine le_trans (integral_mono hi (countAt_integrable P.meas k (fun j ↦ |w j|) q) ?_)
    (P.moment ht k (fun _ _ ↦ abs_nonneg _) hb hR q)
  intro ω
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs ..).trans ?_) q
  exact sum_le_sum fun j _ ↦ by rw [abs_mul,abs_of_nonneg (point_nonneg ..)]

end Occupation

end
end
end PolynomialVisits
