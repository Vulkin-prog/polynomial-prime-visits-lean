module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar Charlier polynomials

The recurrence is the adjoint of first difference under Poisson measure.
It makes the value at zero explicit and involves no infinite series.
-/

namespace PolynomialVisits
open Real

@[expose] public section
noncomputable section

/-- Monic Charlier polynomial of order `k` evaluated at a count `x`. -/
def monic (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, x => x * monic t k (x-1) - t * monic t k x

@[simp] theorem monic_zero (t : ℝ) (x : ℕ) : monic t 0 x = 1 := rfl

theorem monic_succ (t : ℝ) (k x : ℕ) :
    monic t (k+1) x = x * monic t k (x-1) - t * monic t k x := rfl

/-- The lowering identity, valid also at the boundary `x = 0`. -/
theorem monic_shift (t : ℝ) (k x : ℕ) :
    monic t (k+1) (x+1) = monic t (k+1) x + (k+1 : ℝ) * monic t k x := by
  induction k generalizing x with
  | zero => simp [monic_succ]; ring
  | succ k ih =>
    rw [monic_succ t (k+1), monic_succ t (k+1), Nat.succ_sub_one, ih x]
    push_cast
    cases x with
    | zero =>
      rw [monic_succ t k 0]
      push_cast
      ring
    | succ x =>
      rw [Nat.succ_sub_one]
      have h := ih x
      have g := monic_succ t k (x+1)
      rw [Nat.succ_sub_one] at g
      push_cast at g ⊢
      linear_combination (x+1 : ℝ) * h - (k+1 : ℝ) * g

/-- The norm scale for Poisson mass. -/
def scale (t : ℝ) (k : ℕ) : ℝ := √(t ^ k * k.factorial)

/-- The normalized polynomials `C_k(x;t)` of §6. -/
def charlier (t : ℝ) (k x : ℕ) : ℝ := monic t k x / scale t k

theorem scale_pos {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 < scale t k := by
  unfold scale
  have h := Nat.factorial_pos k
  positivity

theorem scale_sq {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    scale t k ^ 2 = t ^ k * k.factorial :=
  sq_sqrt (mul_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))

theorem scale_ratio {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (k : ℕ) :
    t ^ k * k.factorial / (scale t k * scale s k) = (√(t/s)) ^ k := by
  rw [← scale_sq ht.le, sq, mul_div_mul_left _ _ (scale_pos ht k).ne']
  unfold scale
  rw [← sqrt_div (by positivity), mul_div_mul_right _ _ (by positivity : (k.factorial : ℝ) ≠ 0),
    ← div_pow, ← sq_sqrt (div_pos ht hs).le, ← pow_mul, mul_comm 2 k, pow_mul,
    sqrt_sq (by positivity), sq_sqrt (div_pos ht hs).le]

@[simp] theorem charlier_zero (t : ℝ) (x : ℕ) : charlier t 0 x = 1 := by
  simp [charlier, scale]

end
end
end PolynomialVisits
