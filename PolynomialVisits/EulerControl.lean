module

public import PolynomialVisits.SievedMass
public import PolynomialVisits.SquarefreeMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite logarithmic estimates for prime sums -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {A : Type*} [CommMonoidWithZero A] {N : A →*₀ ℕ}
  {S T : Finset A} {p a : A} {n : ℕ}

def Q (N : A →*₀ ℕ) (S : Finset A) := ∑ p ∈ S, (w N p)^2

theorem upper_small_log {x : ℝ} (hx : 0 ≤ x) : x - x^2 ≤ log (1+x) := by
  have ht := log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1+x))
  rw [log_inv] at ht
  have hu : x - x^2 ≤ 1 - (1+x)⁻¹ := by
    field_simp
    linarith [pow_nonneg hx 3]
  linarith

theorem lower_small_log {x : ℝ} (hx : x ≤ 1/2) : -log (1-x) ≤ x + 2*x^2 := by
  have ht : 0 < 1-x := by linarith
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr ht)).trans ?_
  field_simp
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]

theorem log_cost_upper (N : A →*₀ ℕ) (S : Finset A) :
    W N S - Q N S ≤ log (∏ p ∈ S, (1 + w N p)) := by
  rw [log_prod (fun p _ ↦ (add_pos_of_pos_of_nonneg one_pos (w_nonneg N p)).ne'),
    W,Q,←sum_sub_distrib]
  exact sum_le_sum fun p _ ↦ upper_small_log (w_nonneg N p)

theorem log_cost_lower (hS : ∀ p ∈ S, 1 < N p) :
    -log (∏ p ∈ S, (1 - w N p)) ≤ W N S + 2 * Q N S := by
  rw [log_prod (fun p hp ↦ (show 0 < 1 - w N p by linarith [w_le_half (hS p hp)]).ne'),
    ←sum_neg_distrib,W,Q,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun p hp ↦ lower_small_log (w_le_half (hS p hp))

variable [IsCancelMulZero A]
  {c C x : ℝ}

theorem DistinctPrimes.log_estimate (h : DistinctPrimes N T)
    (hx : 0 < x) (hc : 0 < c) (hC : 0 < C)
    (hb : Ball N n S) (he : ∀ a ∈ S, a ≠ 1 → ∃ p ∈ T, p ∣ a)
    (hlo : c*x ≤ W N S)
    {V : Finset A} {m : ℕ} (ht : Ball N m V) (hm : 1 < m)
    (hl : 2 * L N T ≤ log m) (hhi : W N V ≤ C*x) :
    |W N T - log x| ≤ |log c| + |log (2*C)| + 2 * Q N T := by
  have h₀ : 0 < ∏ p ∈ T, (1-w N p) :=
    prod_pos fun p hp ↦ by linarith [w_le_half (h.norm p hp)]
  have he₁ := (mul_le_mul_of_nonneg_left hlo h₀.le).trans (hb.avoided h.norm he)
  have he₂ := log_le_log (mul_pos h₀ (mul_pos hc hx)) he₁
  rw [log_mul h₀.ne' (mul_pos hc hx).ne',log_mul hc.ne' hx.ne',log_one] at he₂
  have hpr : 0 < ∏ p ∈ T, (1+w N p) :=
    prod_pos fun p _ ↦ add_pos_of_pos_of_nonneg one_pos (w_nonneg N p)
  have he₃ := log_le_log hpr ((h.trim ht hm hl).trans (mul_le_mul_of_nonneg_left hhi
    (by norm_num)))
  rw [← mul_assoc,log_mul (by positivity) hx.ne'] at he₃
  have hQ : 0 ≤ Q N T := sum_nonneg fun p _ ↦ sq_nonneg _
  rw [abs_le]
  constructor
  · linarith only [log_cost_lower h.norm,he₂,neg_le_abs (log c),abs_nonneg (log (2*C))]
  · linarith only [hQ,log_cost_upper N T,he₃,le_abs_self (log (2*C)),abs_nonneg (log c)]

end
end
end PolynomialVisits.IdealSums
