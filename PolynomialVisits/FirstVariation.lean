module

public import PolynomialVisits.Mass
public import PolynomialVisits.TwoTimes
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The constant term in §6

The score of Poisson mass has squared norm exactly `1/t`. For means
at successive integer times this makes the uncentered series diverge.
-/

namespace PolynomialVisits
open Real ProbabilityTheory MeasureTheory
open scoped NNReal

@[expose] public section
noncomputable section

def firstMass (t : ℝ) (x : ℕ) := (if x = 0 then 0 else mass t (x-1)) - mass t x

/-- Backward difference equals the parameter derivative, including at the origin. -/
theorem mass_deriv (t : ℝ) (x : ℕ) :
    HasDerivAt (fun s ↦ mass s x) (firstMass t x) t := by
  have he := ((hasDerivAt_neg t).exp.mul ((hasDerivAt_id' t).fun_pow x)).div_const (x.factorial : ℝ)
  convert! he using 1
  unfold firstMass mass
  cases x with
  | zero => simp
  | succ x =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The same identity in the normalized degree-one basis. -/
theorem firstMass_ch {t : ℝ} (ht : 0 < t) (x : ℕ) :
    firstMass t x = √(1/t) * (mass t x * charlier t 1 x) := by
  obtain _ | x := x
  · simp only [firstMass, ite_true, sub_eq_neg_add, add_zero, charlier, monic_succ, Nat.cast_zero,
      monic_zero, mul_one, scale, pow_one, Nat.factorial_one, Nat.cast_one, sqrt_div
        zero_le_one, sqrt_one]
    have hs := sqrt_pos_of_pos ht
    field_simp
    rw [sq_sqrt ht.le]
  · simpa [firstMass] using mass_raise ht 0 (x+1) (by omega)

theorem scalar_square {t : ℝ} (ht : 0 < t) (k : ℕ) :
    HasSum (fun x ↦ mass t x * charlier t k x ^ 2) 1 := by
  let r : ℝ≥0 := ⟨t, ht.le⟩
  have h : HasLaw id (poissonMeasure r) (poissonMeasure r) := HasLaw.id
  have hz : HasLaw (id + (fun _ : ℕ ↦ (0 : ℕ))) (poissonMeasure r) (poissonMeasure r) := by
    exact h.congr (Filter.Eventually.of_forall fun x ↦ Nat.add_zero x)
  have hu := charlier_pair h aemeasurable_const (indepFun_const_right id 0) hz ht ht k k
  rw [HasMean.discrete] at hu
  have hr : (r : ℝ) ≠ 0 := ht.ne'
  rw [ite_eq_left rfl, div_self hr, sqrt_one, one_pow] at hu
  refine hu.congr_fun fun x ↦ ?_
  rw [poissonMeasure_real_singleton, Pi.add_apply, add_zero, id_eq, sq]
  rfl

theorem firstMass_energy {t : ℝ} (ht : 0 < t) :
    HasSum (fun x ↦ firstMass t x ^ 2 / mass t x) (1/t) := by
  have hh := (scalar_square ht 1).mul_left (1/t)
  rw [mul_one] at hh
  refine hh.congr_fun fun x ↦ ?_
  have hp := mass_pos ht x
  rw [firstMass_ch ht, mul_pow, sq_sqrt (by positivity), mul_pow]
  field_simp

theorem firstMass_diverges :
    ¬Summable (fun n : ℕ ↦ ∑' x, firstMass (n+1 : ℝ) x ^ 2 / mass (n+1 : ℝ) x) := by
  have he (n : ℕ) := (firstMass_energy (show 0 < (n+1 : ℝ) by positivity)).tsum_eq
  simp_rw [he, one_div]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (not_congr (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1)).mpr not_summable_natCast_inv

end
end
end PolynomialVisits
