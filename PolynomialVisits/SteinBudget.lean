module

public import PolynomialVisits.Annulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both central estimates at the changed reference rates -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E P K : ℝ} {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}
  {Y : Type*} [AddCommGroup Y] {φ : (ι → ℤ) →+ Y} {W : ℕ → ℝ}
variable {u : ℕ → ι → ℝ≥0} {i : ι} {x : ι → ℤ}
  {a b : ℕ → (ι → ℤ) → ℂ}

theorem stein_scale_ratio {b s d x : ℝ} (hd : 0 < d) (hj : 0 < (j:ℝ))
    (hs : d*j ≤ s) (hx : |x| ≤ b*j) :
    ‖((x/s:ℝ):ℂ)‖^2 ≤ (b/d)^2 := by
  have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) hj
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hs₀]
  refine (div_le_div_of_nonneg_right hx hs₀.le).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hs).trans_eq
    (mul_div_mul_right _ _ hj.ne')

theorem perturb_ratio {s d x : ℝ} (hd : 0 < d) (hj : 0 < (j:ℝ))
    (hs : d*j ≤ s) (hx : |x| ≤ E) :
    ‖((x/s:ℝ):ℂ)‖^2 ≤ (E/d)^2 * (1 / (j:ℝ)^2) := by
  have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
  have he := (abs_nonneg _).trans hx
  have hm : ‖((x/s:ℝ):ℂ)‖ ≤ E / (d*j) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hs₀]
    exact (div_le_div_of_nonneg_right hx hs₀.le).trans
      (div_le_div_of_nonneg_left he (by positivity) hs)
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq ?_
  rw [← div_div, div_pow]
  ring

def steinBudget (d h : ℕ) (δ B C E : ℝ) :=
  2 * ((B/δ)^2 * (deltaBudget d h δ C E + 2 * ringBudget d h δ B C E)
    + (E/δ)^2 * changeBudget d h δ C E)

variable (H : Joint μ r N U Z L M h J δ B C D) (A : Atoms μ r Z J φ W P K)
  (V : NearRates r u J δ E)

include V in
omit [DecidableEq ι] [Fintype ι] in
theorem NearRates.ref_pos (hj : j ∈ J) (i : ι) : 0 < (u j i:ℝ) :=
  lt_of_lt_of_le (by linarith [V.large j hj]) (V.lower j hj i)

include H V in
omit [IsProbabilityMeasure μ] in
theorem Joint.stein_cell_budget (hj : j ∈ J) (i : ι) (f : (ι → ℤ) → ℂ) :
    innerError r δ j (stein i (u j i) f) ≤
      2 * ((B/δ)^2 * (halfError r δ j (delta i f) +
      2 * errorSq (annulus (fun i ↦ r i j) (δ*j)) (qMass (fun i ↦ r i j)) f)
        + (E/δ)^2 * (1 / (j:ℝ)^2 * innerError r δ j f)) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast H.time hj
  have ht := H.positive hj
  have hs (a : ι) : 4 * (δ*j/2) ≤ (r a j:ℝ) := by
    linarith [H.small j (H.times hj) a,V.large j hj]
  have hc := stein_energy i f ht hs (by linarith [V.large j hj])
  have hz : |(r i j:ℝ)| ≤ B*j := by rw [abs_of_pos (ht i)]; exact H.upper j hj i
  have he : |(r i j:ℝ) - u j i| ≤ E := by rw [abs_sub_comm]; exact V.close j hj i
  have h₁ := stein_scale_ratio H.radius hj' (V.lower j hj i) hz
  have h₂ := perturb_ratio H.radius hj' (V.lower j hj i) he
  rw [stein_parameters (t := fun a ↦ r a j) i f (ht i) (V.ref_pos hj i).ne',innerError]
  refine (errorSq_add (fun x _ ↦ qMass_nonneg _ x) _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [errorSq_scale,errorSq_scale, ← mul_assoc ((E/δ)^2)]
  exact add_le_add (mul_le_mul h₁ hc (qError_nonneg _ _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (qError_nonneg _ _ _))

include H V in
theorem Joint.stein_budget (hF : UnitTest μ F)
    (ha : ∑ j ∈ J, boxCost r δ j (a j) ≤ centralConstant (Fintype.card ι) h δ C) (i : ι) :
    ∑ j ∈ J, innerError r δ j (stein i (u j i) (adjusted μ r N U u F a j)) ≤
      steinBudget (Fintype.card ι) h δ B C E := by
  refine (sum_le_sum (s := J) (fun j hj ↦ H.stein_cell_budget V hj i
    (adjusted μ r N U u F a j))).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (H.delta_budget V hF ha i) (mul_le_mul_of_nonneg_left
      (H.annular V hF ha) (by norm_num))) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (H.change_budget V hF ha) (sq_nonneg _))) (by norm_num)

end
end
end PolynomialVisits
