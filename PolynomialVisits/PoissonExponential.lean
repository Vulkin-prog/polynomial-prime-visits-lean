module

public import PolynomialVisits.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Chernoff bounds for counts in a moving box -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ℕ} {u : ℝ≥0} {s δ B : ℝ} {j : ℕ}

omit [IsProbabilityMeasure μ] in
theorem poisson_exponential (hX : HasLaw X (poissonMeasure u) μ) (s : ℝ) :
    HasMean μ (fun ω ↦ exp (s * ((X ω:ℝ) - u))) (exp (u * (exp s - 1 - s))) := by
  let v : ℝ≥0 := ⟨u * exp s, by positivity⟩
  rw [HasMean.comp_iff hX (fun n ↦ exp (s * ((n:ℝ) - u))), HasMean.discrete]
  have h := (hasSum_one_poissonMeasure v).mul_left (exp (u * (exp s - 1 - s)))
  rw [mul_one] at h
  refine h.congr_fun fun n ↦ ?_
  rw [poissonMeasure_real_singleton]
  change mass u n * _ = _ * (exp (-(u * exp s)) * (u * exp s)^n / (n.factorial:ℝ))
  rw [mass, mul_pow, ← exp_natCast_mul]
  have he : exp (-(u:ℝ)) * exp (s * ((n:ℝ) - u)) =
      exp (u * (exp s - 1 - s)) * exp (-(u * exp s)) * exp (n * s) := by
    simp only [← exp_add]
    congr 1
    ring
  calc
    _ = exp (-(u:ℝ)) * exp (s * ((n:ℝ) - u)) * ((u:ℝ)^n / n.factorial) := by ring
    _ = _ := by rw [he]; ring

theorem poisson_chernoff (hX : HasLaw X (poissonMeasure u) μ) (hM : Measurable X)
    (hs : 0 ≤ s) (hu : s ≤ 1) (R : ℝ) :
    μ.real {ω | R < |(X ω:ℝ) - u|} ≤ 2 * exp (u * s^2 - s * R) := by
  let f (z : ℝ) (ω : Ω) := exp (z * ((X ω:ℝ) - u))
  let T := {ω | R < |(X ω:ℝ) - u|}
  have ht : MeasurableSet T :=
    hM (Set.to_countable {x : ℕ | R < |(x:ℝ) - u|}).measurableSet
  have he := poisson_exponential hX s
  have he' := poisson_exponential hX (-s)
  have hc : μ.real T * exp (s*R) ≤ exp (u * (exp s - 1 - s)) + exp (u * (exp (-s) - 1 - -s)) := by
    rw [← he.2, ← he'.2, ← integral_add he.1 he'.1]
    rw [← smul_eq_mul, ← integral_indicator_const _ ht]
    apply integral_mono ((integrable_const _).indicator ht) (he.1.add he'.1)
    intro ω
    simp only [Set.indicator, T, Set.mem_ofPred, Pi.add_apply]
    split
    · rename_i h
      rw [lt_abs] at h
      rcases h with h | h
      · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hs))
          (exp_pos _).le
      · apply le_add_of_nonneg_of_le (exp_pos _).le
        rw [exp_le_exp, neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left h.le hs
    · positivity
  have hb (z : ℝ) (hz : |z| ≤ 1) : exp (u * (exp z - 1 - z)) ≤ exp (u * z^2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_exp_sub_one_sub_id_le hz)) u.coe_nonneg)
  have hp := hb s (by simpa [abs_of_nonneg hs] using hu)
  have hm := hb (-s) (by simpa [abs_of_nonneg hs] using hu)
  rw [neg_sq] at hm
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _), two_mul]
  exact hc.trans (add_le_add hp hm)

def tilt (B δ : ℝ) := min 1 (δ / (4 * B))
def geom (B δ : ℝ) := exp (-(tilt B δ * δ / 8))

theorem tilt_pos (hb : 0 < B) (hd : 0 < δ) : 0 < tilt B δ := by unfold tilt; positivity
theorem geom_lt (hb : 0 < B) (hd : 0 < δ) : geom B δ < 1 :=
  exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos (tilt_pos hb hd) hd) (by norm_num)))

theorem poisson_central (hX : HasLaw X (poissonMeasure u) μ) (hM : Measurable X)
    (hb : 0 < B) (hd : 0 < δ) (hu : (u:ℝ) ≤ B * j) :
    μ.real {ω | δ * j / 2 < |(X ω:ℝ) - u|} ≤ 2 * (geom B δ ^ j)^2 := by
  let z := tilt B δ
  have hz : 0 < z := tilt_pos hb hd
  refine (poisson_chernoff hX hM hz.le (min_le_left _ _) _).trans ?_
  unfold geom
  rw [← exp_natCast_mul, sq (exp _), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  have hx := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp
    (show z ≤ δ / (4 * B) from min_le_right _ _)
  have he := mul_le_mul_of_nonneg_right hx (show 0 ≤ z * j by positivity)
  have hh := mul_le_mul_of_nonneg_right hu (sq_nonneg z)
  unfold z at *
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℕ → ℝ≥0}
  {N : ι → ℕ → Ω → ℕ} {L M : ℕ}

theorem Counts.poisson_far (hn : Counts μ r N L M) (hj : j ∈ Icc L M)
    (hy : ∀ a, Measurable (N a j))
    (hb : 0 < B) (hd : 0 < δ) (hu : ∀ a, (r a j:ℝ) ≤ B * j) :
    μ.real (far (fun a ↦ r a j) (δ * j) (liftN N j)) ≤
      2 * Fintype.card ι * (geom B δ ^ j)^2 := by
  let E (a : ι) := {ω | δ * j / 2 < |(N a j ω:ℝ) - r a j|}
  have hh : far (fun a ↦ r a j) (δ * j) (liftN N j) ⊆ ⋃ a ∈ (univ : Finset ι), E a := by
    intro ω hw
    by_contra he
    apply hw
    refine mem_box.mpr fun a ↦ ?_
    have hx : ω ∉ E a := fun h ↦ he (Set.mem_iUnion₂.mpr ⟨a,mem_univ _,h⟩)
    simpa [liftN] using (le_of_not_gt hx : |(N a j ω:ℝ) - r a j| ≤ δ * j / 2)
  refine ((measureReal_mono hh (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le univ E)).trans ?_
  have hi (a : ι) (_ : a ∈ (univ : Finset ι)) :=
    poisson_central (hn.law a j hj) (hy a) hb hd (hu a)
  refine (sum_le_sum hi).trans_eq ?_
  rw [sum_const, nsmul_eq_mul,card_univ]
  ring

theorem geom_sum (hb : 0 < B) (hd : 0 < δ) (J : Finset ℕ) :
    ∑ j ∈ J, geom B δ ^ j ≤ (1-geom B δ)⁻¹ := by
  have hp : 0 < geom B δ := exp_pos _
  rw [← tsum_geometric_of_lt_one hp.le (geom_lt hb hd)]
  exact (summable_geometric_of_lt_one hp.le (geom_lt hb hd)).sum_le_tsum J
    (fun _ _ ↦ by positivity)

end
end
end PolynomialVisits
