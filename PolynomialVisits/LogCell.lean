module

public import PolynomialVisits.Divergence
public import PolynomialVisits.Mass
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The logarithmic cost of one Poisson cell -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

theorem factorial_upper (n : ℕ) :
    log n.factorial ≤ n * log (n:ℝ) - n + log (n:ℝ) / 2 + 1 := by
  cases n with
  | zero => norm_num
  | succ k =>
    have hh := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.zero_add,
      Stirling.log_stirlingSeq_formula,Nat.factorial_one,Nat.cast_one,log_one,mul_one,
      one_div,log_inv,log_exp] at hh
    have hn : 0 < (↑(k+1:ℕ):ℝ) := by positivity
    rw [log_mul (by norm_num) hn.ne', log_div hn.ne' (exp_pos _).ne', log_exp] at hh
    linarith

theorem scalar_log_cost {t : ℝ} (ht : 0 < t) (n : ℕ) :
    -log (mass t n) ≤ (n-t)^2/t + log (n:ℝ)/2 + 1 := by
  have hh := psi_quadratic (Nat.cast_nonneg n) ht
  have he : (n:ℝ) * log (n/t) = n * (log (n:ℝ) - log t) := by
    rcases n with _|n
    · simp
    rw [log_div (by positivity) ht.ne']
  rw [psi,he] at hh
  rw [mass, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow]
  linarith [factorial_upper n]

theorem log_cell_index {t B j : ℝ} (hj : 1 ≤ j) (ht : t ≤ B*j)
    (ht' : 0 < t) (n : ℕ) :
    log (n:ℝ) ≤ log j + B + (n-t)^2/j := by
  have hj' : 0 < j := by linarith
  have hb : 0 < B := pos_of_mul_pos_left (ht'.trans_le ht) hj'.le
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, log_zero]
    exact add_nonneg (add_nonneg (log_nonneg hj) hb.le) (by positivity)
  have he := log_le_sub_one_of_pos (show 0 < (n:ℝ) / j by positivity)
  rw [log_div (by positivity) hj'.ne'] at he
  have h : (n:ℝ) / j ≤ (n-t)^2/j + B + 1 := by
    rw [div_le_iff₀ hj', add_mul, add_mul, div_mul_cancel₀ _ hj'.ne']
    nlinarith [sq_nonneg ((n:ℝ)-t-1/2)]
  linarith

theorem log_cell {t H B j : ℝ} (hj : 1 ≤ j) (hh : 0 < H) (ht : H*j ≤ t) (hu : t ≤ B*j)
    (n : ℕ) : -log (mass t n) ≤ log j / 2 + (1 + B / 2) + (1/H + 1/2)*((n-t)^2/j) := by
  have hj' : 0 < j := by linarith
  have ht' := lt_of_lt_of_le (mul_pos hh hj') ht
  have he := div_le_div_of_nonneg_left (sq_nonneg ((n:ℝ)-t)) (mul_pos hh hj') ht
  rw [show ((n:ℝ)-t)^2/(H*j) = (1/H)*(((n:ℝ)-t)^2/j) by ring] at he
  linarith [log_cell_index hj hu ht' n, scalar_log_cost ht' n]

end
end
end PolynomialVisits
