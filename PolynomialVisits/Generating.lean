module

public import PolynomialVisits.Charlier
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The generating function in §6

The exponential series gives the initial count. Increasing the count
by one multiplies the generating function by a linear polynomial.
-/

namespace PolynomialVisits
open Real

@[expose] public section
noncomputable section

theorem monic_at_zero (t : ℝ) (k : ℕ) : monic t k 0 = (-t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [monic_succ, ih, pow_succ]
    push_cast
    ring

private theorem next_monic_term (t : ℝ) (z : ℂ) (k x : ℕ) :
    (monic t (k+1) (x+1) : ℂ) * z ^ (k+1) / (k+1).factorial =
    (monic t (k+1) x : ℂ) * z ^ (k+1) / (k+1).factorial +
      z * ((monic t k x : ℂ) * z ^ k / k.factorial) := by
  rw [monic_shift, Nat.factorial_succ]
  push_cast
  have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [pow_succ]
  field_simp

/-- Entire exponential generating function of the monic polynomials. -/
theorem monic_generating (t : ℝ) (z : ℂ) (x : ℕ) :
    HasSum (fun k ↦ (monic t k x : ℂ) * z ^ k / k.factorial)
      (Complex.exp (-(t : ℂ) * z) * (1+z) ^ x) := by
  induction x with
  | zero =>
    simp only [pow_zero, mul_one, monic_at_zero, Complex.ofReal_pow, Complex.ofReal_neg, ← mul_pow,
      Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  | succ x ih =>
    apply (hasSum_nat_add_iff' 1).mp
    have hu := ((hasSum_nat_add_iff' 1).mpr ih).add (ih.mul_left z)
    simp only [Finset.sum_range_one, monic_zero, Complex.ofReal_one, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at hu ⊢
    convert! hu.congr_fun (fun k ↦ next_monic_term t z k x) using 1
    ring

theorem scale_eq_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    scale t k = (√t) ^ k * √(k.factorial : ℝ) := by
  unfold scale
  rw [sqrt_mul (pow_nonneg ht _)]
  have he : √(t ^ k) = (√t) ^ k := by
    conv => lhs; rw [← sq_sqrt ht, ← pow_mul, mul_comm 2, pow_mul, sqrt_sq (by positivity)]
  rw [he]

private theorem normalized_term {t : ℝ} (ht : 0 < t) (z : ℂ) (x k : ℕ) :
    (charlier t k x : ℂ) * z ^ k / (√(k.factorial : ℝ) : ℂ) =
    (monic t k x : ℂ) * (z / (√t : ℂ)) ^ k / k.factorial := by
  rw [charlier, Complex.ofReal_div, scale_eq_sqrt_pow ht.le, Complex.ofReal_mul,
    Complex.ofReal_pow, div_pow]
  have he : (√(k.factorial : ℝ) : ℂ) ^ 2 = k.factorial := by
    rw [← Complex.ofReal_pow, sq_sqrt (by positivity), Complex.ofReal_natCast]
  rw [← he]
  simp only [div_eq_mul_inv, mul_inv, sq]
  ring

/-- Exactly the series of (gen), for every complex argument. -/
theorem charlier_generating {t : ℝ} (ht : 0 < t) (z : ℂ) (x : ℕ) :
    HasSum (fun k ↦ (charlier t k x : ℂ) * z ^ k / (√(k.factorial : ℝ) : ℂ))
      (Complex.exp (-(√t : ℂ) * z) * (1 + z / (√t : ℂ)) ^ x) := by
  have he : -(t : ℂ) * (z / (√t : ℂ)) = -(√t : ℂ) * z := by
    have hn : (√t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos ht).ne'
    have hsq : (√t : ℂ) ^ 2 = (t : ℂ) := by rw [← Complex.ofReal_pow, sq_sqrt ht.le]
    rw [← hsq]
    field_simp
  rw [← he]
  exact (monic_generating t (z / (√t : ℂ)) x).congr_fun (normalized_term ht z x)

end
end
end PolynomialVisits
