module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two remainders in §7

The relative entropy density is controlled by a square-integrable error,
a variation error and a single logarithmic moment. The result is pointwise
first, so no support or measurability assumptions enter the algebra.
-/

namespace PolynomialVisits
open Real Finset

@[expose] public section
noncomputable section

/-- Relative entropy density including the affine correction.
Lean's logarithm at zero gives the continuous value when `p = 0`. -/
def psi (p q : ℝ) : ℝ := p * log (p / q) - p + q

/-- Weight of the log likelihood ratio on the upper tail. -/
def score (p q : ℝ) := 1 + max (log (p / q)) 0

variable {p q a b : ℝ}

theorem psi_nonneg (hp : 0 ≤ p) (hq : 0 < q) : 0 ≤ psi p q := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa [psi] using hq.le
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [← inv_div, log_inv, inv_div, mul_sub, mul_div_cancel₀ _ hp.ne'] at h
  unfold psi
  linarith

theorem psi_quadratic (hp : 0 ≤ p) (hq : 0 < q) : psi p q ≤ (p-q)^2/q := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [psi, sq, hq.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq)) hp.le
  unfold psi
  calc
    _ ≤ p*(p/q-1)-p+q := by linarith
    _ = _ := by field_simp; ring

theorem psi_upper (hq : 0 < q) (h : q ≤ p) : psi p q ≤ (p-q) * score p q := by
  have hp := hq.trans_le h
  have aux := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq)) hq.le
  rw [mul_sub, mul_div_cancel₀ _ hq.ne'] at aux
  unfold psi score
  rw [max_eq_left (log_nonneg ((one_le_div hq).mpr h))]
  linarith

theorem psi_lower (hp : 0 ≤ p) (hq : 0 < q) (h : p ≤ q) : psi p q ≤ q-p := by
  have := log_nonpos (div_nonneg hp hq.le) ((div_le_one hq).mpr h)
  unfold psi
  linarith [mul_nonpos_of_nonneg_of_nonpos hp this]

theorem psi_linear (hp : 0 ≤ p) (hq : 0 < q) : psi p q ≤ |p-q| * score p q := by
  rcases le_total q p with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact psi_upper hq h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact (psi_lower hp hq h).trans (le_mul_of_one_le_right (sub_nonneg.mpr h)
      (by unfold score; linarith [le_max_right (log (p/q)) 0]))

/-- An adjustable form of the split in the proof of Theorem 1.1.
At `r = 2` the quadratic and variation multipliers are 4 and 2. -/
theorem psi_split {r : ℝ} (hr : 1 < r) (hp : 0 ≤ p) (hq : 0 < q) (hd : p-q = a+b) :
    psi p q ≤ (r^2 * (a^2 / q) + (r/(r-1))*|b|) +
      √((r/(r-1))*|b|) * (√p * score p q) := by
  have hr₀ : 0 < r := by linarith
  have hr₁ : 0 < r-1 := by linarith
  have hs : 0 ≤ score p q := by unfold score; positivity
  have h1 : 0 ≤ r^2*(a^2/q) := by positivity
  have h2 : 0 ≤ r/(r-1)*|b| := by positivity
  have h3 : 0 ≤ √(r/(r-1)*|b|)*(√p*score p q) := by positivity
  by_cases small : |p-q| ≤ r*|a|
  · have hh := pow_le_pow_left₀ (abs_nonneg _) small 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    have := div_le_div_of_nonneg_right hh hq.le
    rw [mul_div_assoc] at this
    linarith [psi_quadratic hp hq]
  · have hb : |p-q| ≤ r / (r-1) * |b| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr₁]
      have bound : |p-q| ≤ |a|+|b| := hd ▸ abs_add_le a b
      linarith [mul_le_mul_of_nonneg_left bound hr₀.le]
    rcases le_total p q with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hb
      linarith [psi_lower hp hq h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hb
      have hh : p-q ≤ √(r/(r-1)*|b|) * √p := by
        rw [← sqrt_mul h2, le_sqrt (sub_nonneg.mpr h) (by positivity)]
        rw [sq]
        exact mul_le_mul hb (by linarith) (sub_nonneg.mpr h) h2
      linarith [psi_upper hq h, mul_le_mul_of_nonneg_right hh hs]

end
end
end PolynomialVisits
