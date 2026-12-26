module

public import PolynomialVisits.ShiftMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Controlling long shifts and the mean displacement -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}

def meanShift (μ : Measure Ω) (F : Ω → ℂ) (U : Ω → ι → ℤ) (a : ι) :=
  ∫ ω, F ω * (U ω a : ℂ) ∂μ

def atomR (t : ι → ℝ≥0) (X Y : Ω → ι → ℤ) (μ : Measure Ω) (F : Ω → ℂ)
    (U : Ω → ι → ℤ) (x : ι → ℤ) :=
  weightedLaw μ F X x - weightedLaw μ F Y x - correction t (meanShift μ F U) x

theorem one_test (μ : Measure Ω) : UnitTest μ (fun _ ↦ 1) :=
  ⟨aestronglyMeasurable_const, by simp⟩

omit [DecidableEq ι] in
theorem Counts.poisson_law (hn : Counts μ r N L M) (hj : j ∈ Icc L M) :
    qC (fun a ↦ r a j) = weightedLaw μ (fun _ ↦ 1) (liftN N j) := by
  funext x
  have he := hn.centered_cell hj (one_test μ) x
  have hz : centered μ N (fun _ ↦ 1) j = 0 := by
    funext y
    simp [centered]
  rw [hz] at he
  have h : extendCounts (0 : (ι → ℕ) → ℂ) x = 0 := by simp [extendCounts]
  rw [h] at he
  simpa using (sub_eq_zero.mp he.symm).symm

theorem length_le_power (n : ℕ) : 1 + (n : ℝ) ≤ (2:ℝ)^n := by
  simpa only [mul_one, one_add_one_eq_two] using one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) n

theorem large_shift_cost {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : R < n) :
    1 + (n:ℝ) ≤ (32:ℝ)^n / R^4 := by
  rw [le_div_iff₀ (by positivity)]
  have he : R ≤ (2:ℝ)^n := by linarith [length_le_power n]
  refine (mul_le_mul (length_le_power n) (pow_le_pow_left₀ hR.le he 4)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_succ' ((2:ℝ)^n) 4, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

omit [DecidableEq ι] in
theorem short_shift_cost (n : ℕ) : 1 + (n:ℝ) ≤ 32^n :=
  (length_le_power n).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem ShiftMoment.coord_int {C : ℝ} (hm : ShiftMoment μ U C) (hU : Measurable U) (a : ι) :
    Integrable (fun ω ↦ (U ω a : ℂ)) μ := by
  apply hm.1.mono' ((Measurable.of_discrete
    (f := fun w : ι → ℤ ↦ (w a : ℂ))).comp hU).aestronglyMeasurable
  filter_upwards with ω
  rw [Function.comp_apply, Complex.norm_intCast]
  linarith [coord_le_length (U ω) a, short_shift_cost (length₁ (U ω))]

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem ShiftMoment.coord {C : ℝ} (hm : ShiftMoment μ U C) (hU : Measurable U)
    (hF : UnitTest μ F) (a : ι) :
    ‖meanShift μ F U a‖ ≤ C := by
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae ((hm.coord_int hU a).bdd_mul hF.1 hF.2).norm hm.1 ?_).trans hm.2)
  filter_upwards [hF.2] with ω hw
  rw [norm_mul, Complex.norm_intCast]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans
    ((coord_le_length _ _).trans (by linarith [short_shift_cost (length₁ (U ω))]))

def discard (U : Ω → ι → ℤ) (R : ℝ) (F : Ω → ℂ) :=
  {ω | R < (length₁ (U ω) : ℝ)}.indicator F

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem UnitTest.discarded (hF : UnitTest μ F) (hU : Measurable U) (R : ℝ) :
    UnitTest μ (discard U R F) := by
  apply hF.cut
  exact hU (Set.to_countable {w | R < (length₁ w : ℝ)}).measurableSet

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem tail_indicator (hF : UnitTest μ F) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ‖discard U R F ω‖ * (1 + (length₁ (U ω) : ℝ)) ≤
      (32:ℝ)^length₁ (U ω) / R^4 := by
  filter_upwards [hF.2] with ω hw
  by_cases h : R < (length₁ (U ω) : ℝ)
  · simpa only [discard, Set.indicator, Set.mem_ofPred, h, ite_true] using
      (mul_le_of_le_one_left (by positivity) hw).trans (large_shift_cost hR h)
  · simp only [discard, Set.indicator, Set.mem_ofPred, h, ite_false, norm_zero, zero_mul]
    positivity

variable {C R : ℝ} (hm : ShiftMoment μ U C) (hU : Measurable U) (hF : UnitTest μ F)
  (hR : 0 < R)

include hm hU hF hR
omit [DecidableEq ι] in
theorem ShiftMoment.discard_mass :
    (∫ ω, ‖discard U R F ω‖ ∂μ) ≤ C / R^4 := by
  have he := hm.1.div_const (R^4)
  refine (integral_mono_ae (hF.discarded hU R).int.norm he ?_).trans ?_
  · filter_upwards [tail_indicator (U := U) hF hR] with ω hw
    exact (le_mul_of_one_le_right (norm_nonneg _) (by simp : 1 ≤ 1 + (length₁ (U ω) : ℝ))).trans hw
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hm.2 (by positivity)

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem ShiftMoment.discard_coord (a : ι) :
    ‖meanShift μ (discard U R F) U a‖ ≤ C / R^4 := by
  have hd := hF.discarded hU R
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae ((hm.coord_int hU a).bdd_mul hd.1 hd.2).norm
      (hm.1.div_const (R^4)) ?_).trans ?_)
  · filter_upwards [tail_indicator (U := U) hF hR] with ω hw
    rw [norm_mul, Complex.norm_intCast]
    exact (mul_le_mul_of_nonneg_left (by linarith [coord_le_length (U ω) a] :
      |(U ω a : ℝ)| ≤ 1 + (length₁ (U ω) : ℝ)) (norm_nonneg _)).trans hw
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hm.2 (by positivity)

end
end
end PolynomialVisits
