module

public import PolynomialVisits.SieveBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform superexponential remainder by evaluating an elementary symmetric sum at u+2 -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {N n r d : ℕ} {S T : Finset ℕ} {H C L c u σ : ℝ} {x : ℕ → ℝ}
  {B R : Fin n → Finset ℕ}

def loss (c u : ℝ) := exp (-(c*u*log (2+u)))

structure Regime (C c L u : ℝ) : Prop where
  constant : 0 ≤ C
  rate : 0 < c
  length : 0 < L
  size : 1 ≤ u
  room : 10 ≤ c*u
  weight : 1 ≤ log (2+u)
  band : 20*C ≤ c*log (2+u)
  total : 18*C ≤ 500*c*u
  range : u*log (2+u) ≤ 2*L

theorem Regime.pos (h : Regime C c L u) : 0 < u := zero_lt_one.trans_le h.size

theorem Regime.small (h : Regime C c L u) : 2 * loss c u ≤ 1/4 := by
  have he : 8 ≤ exp (c*u*log (2+u)) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith [h.room,le_mul_of_one_le_right (show 0 ≤ c*u by linarith [h.room]) h.weight]
  rw [loss,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith

theorem Regime.tail_one (h : Regime C c L u)
    (hx : ∀ i, ∑ p ∈ B i, x p ≤ 4*C) (i : Fin n) :
    blockTail B (orderAt (initial c u)) x (2+u) i ≤ loss c u * (1/2)^i.val := by
  have ht := h.size
  have h₀ := h.constant
  have h₁ := h.weight
  have h₂ : c*u ≤ ↑(initial c u) := Nat.le_ceil _
  have h₃ : (2+u+2)*(∑ p ∈ B i, x p) ≤ c*u*log (2+u) := by
    refine (mul_le_mul_of_nonneg_left (hx i) (by linarith)).trans ?_
    have h₄ := mul_le_mul_of_nonneg_right (show 2+u+2 ≤ 5*u by linarith)
      (by linarith : 0 ≤ 4*C)
    linarith only [h₄,mul_le_mul_of_nonneg_right h.band h.pos.le]
  have h₅ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
  rw [blockTail,loss,show (1/2:ℝ) = exp (-log 2) by rw [exp_neg,exp_log (by norm_num),one_div],
    ←exp_natCast_mul,←exp_add,exp_le_exp]
  unfold orderAt
  push_cast
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans h₁),
    mul_le_mul_of_nonneg_left (h₅.trans h₁) (Nat.cast_nonneg (α := ℝ) i.val),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) (zero_le_one.trans h₁),h₁]

theorem half_sum (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,←sum_mul,pow_zero]
    linarith

theorem Regime.tail (h : Regime C c L u) (hx : ∀ i, ∑ p ∈ B i, x p ≤ 4*C) :
    ∑ i, blockTail B (orderAt (initial c u)) x (2+u) i ≤ 2 * loss c u := by
  refine le_trans (sum_le_sum fun i _ ↦ h.tail_one hx i) ?_
  rw [←mul_sum,mul_comm 2,Fin.sum_univ_eq_sum_range (fun i ↦ (1/2:ℝ)^i)]
  exact mul_le_mul_of_nonneg_left (half_sum n) (exp_pos _).le

end
end
end PolynomialVisits.Relative
