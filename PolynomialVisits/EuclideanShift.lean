module

public import PolynomialVisits.ShiftMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Euclidean shift tails imply the required exponential moment -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Ω → ι → ℤ}

def radius (w : ι → ℤ) := √(∑ a, (w a : ℝ)^2)

theorem radius_nonneg (w : ι → ℤ) : 0 ≤ radius w := sqrt_nonneg _

theorem length_radius (w : ι → ℤ) :
    (length₁ w : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * radius w := by
  have hc (a : ι) : ((w a).natAbs:ℝ) ≤ radius w := by
    have hu : |(w a:ℝ)| ≤ radius w :=
      le_sqrt_of_sq_le (by
        rw [sq_abs]
        exact single_le_sum (f := fun b ↦ (w b : ℝ)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ a))
    have hv : ((w a).natAbs:ℝ) = |(w a:ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact hv.le.trans hu
  rw [length₁, Nat.cast_sum]
  refine (sum_le_sum (s := univ) (fun a _ ↦ hc a)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, add_mul, one_mul]
  exact le_add_of_nonneg_right (radius_nonneg _)

theorem length_decay (w : ι → ℤ) :
    (length₁ w : ℝ) * log (2 + (length₁ w:ℝ)) ≤
      ((Fintype.card ι : ℝ) + 1)^2 * (radius w * log (2 + radius w)) := by
  have hr := radius_nonneg w
  have hh := length_radius w
  have ht : 2 + (length₁ w:ℝ) ≤ (2 + radius w)^(Fintype.card ι + 1) := by
    have h := one_add_mul_le_pow (show -2 ≤ 1 + radius w by linarith) (Fintype.card ι + 1)
    rw [← add_assoc, show (1:ℝ) + 1 = 2 by norm_num, Nat.cast_add, Nat.cast_one] at h
    linarith
  have hl := log_le_log (by positivity) ht
  rw [log_pow, Nat.cast_add, Nat.cast_one] at hl
  refine (mul_le_mul hh hl (log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) (length₁ w))]))
    (by positivity)).trans_eq ?_
  ring

/-- The shift hypothesis in the Euclidean norm used in equation (shiftlaw). -/
theorem ShiftMoment.of_radius {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hU : Measurable U)
    (hu : ∀ w, μ.real {ω | U ω = w} ≤ A * exp (-c * radius w * log (2 + radius w))) :
    ShiftMoment μ U
      (shiftConstant A (c / ((Fintype.card ι:ℝ) + 1)^2) (Fintype.card ι)) := by
  apply ShiftMoment.of_law hA (by positivity) hU
  intro w
  refine (hu w).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA)
  have he := mul_le_mul_of_nonneg_left (length_decay w)
    (show 0 ≤ c / ((Fintype.card ι:ℝ) + 1)^2 by positivity)
  rw [← mul_assoc _ (((Fintype.card ι:ℝ) + 1)^2), div_mul_cancel₀ _ (by positivity)] at he
  linarith

end
end
end PolynomialVisits
