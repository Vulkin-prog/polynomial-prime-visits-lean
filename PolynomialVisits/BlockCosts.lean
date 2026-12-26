module

public import PolynomialVisits.TwoProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential bounds for the omitted term and the absolute coefficients -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α : Type*} {S T : Finset α} {x : α → ℝ} {a : α} {m n : ℕ}

def envelope (S : Finset α) (x : α → ℝ) := ∏ p ∈ S, (1+x p)

theorem envelope_le (hx : ∀ a ∈ S, 0 ≤ x a) :
    envelope S x ≤ exp (∑ a ∈ S, x a) := by
  rw [envelope,exp_sum]
  exact Finset.prod_le_prod₀ (fun a ha ↦ add_nonneg zero_le_one (hx a ha)) (fun a _ ↦ by simpa [add_comm] using add_one_le_exp (x a))

theorem exactTerm_exp (hx : ∀ a ∈ S, 0 ≤ x a) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    exactTerm S x n ≤ exp (t * (∑ a ∈ S, x a) - n*log t) := by
  rw [exp_sub,←log_pow,exp_log (by positivity),le_div_iff₀ (by positivity),mul_sum]
  refine le_trans ?_ (envelope_le (S := S) (x := fun a ↦ t * x a)
    (fun a ha ↦ mul_nonneg ht.le (hx a ha)))
  rw [envelope,prod_one_add,exactTerm,series,sum_mul]
  refine sum_le_sum ?_
  intro T hT
  rw [prod_mul_distrib,prod_const]
  have h₀ := prod_nonneg (s := T) (f := x) (fun a ha ↦ hx a (mem_powerset.mp hT ha))
  split_ifs with h
  · rw [one_mul,h,mul_comm]
  rw [zero_mul,zero_mul]
  exact mul_nonneg (pow_nonneg ht.le _) h₀

theorem exp_avoid (hx : ∀ a ∈ S, x a ∈ Set.Icc (0:ℝ) (1/2)) :
    1 ≤ exp (2 * ∑ a ∈ S, x a) * avoid S x := by
  rw [avoid,mul_sum,exp_sum,←prod_mul_distrib]
  refine one_le_prod₀ ?_
  intro a ha
  obtain ⟨h₁,h₂⟩ := hx a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
    (by linarith : 0 ≤ 1 - x a))
  nlinarith

theorem avoid_pos (hx : ∀ a ∈ S, x a ∈ Set.Icc (0:ℝ) (1/2)) :
    0 < avoid S x :=
  prod_pos fun a ha ↦ by linarith [(hx a ha).2]

theorem envelope_relative (hx : ∀ a ∈ S, x a ∈ Set.Icc (0:ℝ) (1/2)) :
    envelope S x ≤ exp (3 * ∑ a ∈ S, x a) * avoid S x := by
  let c := ∑ a ∈ S, x a
  change _ ≤ exp (3*c) * _
  rw [show 3*c = c+2*c by ring,exp_add,mul_assoc]
  exact (envelope_le (fun a ha ↦ (hx a ha).1)).trans
    (le_mul_of_one_le_right (exp_pos _).le (exp_avoid hx))

theorem term_relative (hx : ∀ a ∈ S, x a ∈ Set.Icc (0:ℝ) (1/2))
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    exactTerm S x n ≤ exp ((t+2) * (∑ a ∈ S, x a) - n*log t) * avoid S x := by
  let c := ∑ a ∈ S, x a
  rw [show (t+2) * (∑ a ∈ S, x a) - n*log t =
    (t*c - n*log t) + 2*c by unfold c;ring,exp_add,mul_assoc]
  exact (exactTerm_exp (fun a ha ↦ (hx a ha).1) ht n).trans
    (le_mul_of_one_le_right (exp_pos _).le (exp_avoid hx))

end
end
end PolynomialVisits.Relative
