module

public import PolynomialVisits.RadiusChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison with the error term of the published short-window estimates -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

def paperRate (n : ℕ) := (√(log (2*n)))^3 / √(√n)
def conversion := (1 + 1/log 2) / √(log 2)

theorem conversion_pos : 0 < conversion := by
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  unfold conversion; positivity

theorem rate_linear (hn : 1 ≤ n) : rate n ≤ ell n / √(√n) := by
  have h := zero_lt_one.trans_le (ell_one hn)
  have he : secondLog n ≤ ell n := by
    unfold secondLog;linarith [log_le_sub_one_of_pos h]
  rw [rate,sqrt_div (mul_nonneg h.le (zero_le_one.trans (secondLog_one hn)))]
  exact div_le_div_of_nonneg_right ((sqrt_le_sqrt (mul_le_mul_of_nonneg_left he h.le)).trans_eq
    (sqrt_mul_self h.le)) (sqrt_nonneg _)

theorem rate_paper (hn : 1 ≤ n) : rate n ≤ conversion * paperRate n := by
  have h := log_pos (show (1:ℝ) < 2 by norm_num)
  have he : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb : log 2 ≤ log (2*n) := log_le_log (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr hn))
  have hl := h.trans_le hb
  have hu : 1 ≤ (1/log 2)*log (2*n) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ h,one_mul]; exact hb
  have hh : ell n ≤ (1+1/log 2)*log (2*n) := by
    have hh := log_mul (show (2:ℝ) ≠ 0 by norm_num) he.ne'
    unfold ell; linarith
  rw [conversion,paperRate,←mul_div_assoc]
  refine (rate_linear hn).trans (div_le_div_of_nonneg_right (hh.trans ?_) (sqrt_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he' : (√(log (2*n)))^3 = log (2*n)*√(log (2*n)) := by
    rw [pow_succ,sq_sqrt hl.le]
  rw [he',←mul_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb) (by positivity)

end Short

end
end
end PolynomialVisits
