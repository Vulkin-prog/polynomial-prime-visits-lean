module

public import PolynomialVisits.RoughPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform majorant on each polynomial value -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open Relative
variable {η C A δ : ℝ} {d p K : ℕ} {g : ℕ → ℝ}
open ArithmeticFunction

theorem power_sum (ha : 0 ≤ A) (n : ℕ) :
    ∑ k ∈ range (n+1), A^k ≤ (1+A)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ,pow_succ,mul_add,mul_one]
    exact add_le_add ih (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha (le_add_of_nonneg_left zero_le_one) _) ha)

theorem parts_bound (ha : 0 ≤ A) (hn : n ≠ 0) (x : ℝ) (j : ℕ) :
    ∑ d ∈ parts x j n, A ^ cardFactors d ≤ (1+A)^above x j n := by
  have he := rough_product hn x j (fun k ↦ A^k) (pow_zero _)
  simp only [prod_pow_eq_pow_sum] at he
  simp only [cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
  rw [he,above,←prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
    (fun p _ ↦ power_sum ha _)

theorem above_bound (hx : 1 < x) (hn : n ≠ 0) (hb : (n:ℝ) ≤ exp (log x*B)) (j : ℕ) :
    (above x j n:ℝ) ≤ B*exp j := by
  have hp (p) (h : p ∈ peaks x j n) := peak_prime h
  have he := log_value_sum hp hn hb
  have ht : 0 < log x / exp j := by have := log_pos hx;positivity
  have hu : (above x j n:ℝ) * (log x / exp j) ≤ log x*B := by
    refine le_trans ?_ he
    change ((∑ p ∈ peaks x j n, n.factorization p:ℕ):ℝ) * _ ≤ _
    rw [Nat.cast_sum,sum_subtype (peaks x j n) (p := (· ∈ peaks x j n)) (fun _ ↦ Iff.rfl),sum_mul]
    refine sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hw := log_le_log (zero_lt_one.trans (lower_cut hx j)) (mem_filter.mp p.2).2.le
    have hh := log_cut (log x) j
    rw [exp_log (zero_lt_one.trans hx)] at hh
    exact hh.symm.trans_le hw
  apply le_of_mul_le_mul_right _ ht
  exact hu.trans_eq (by field_simp)

theorem divisor_partial_bound (hx : 1 < x) (hn : n ≠ 0) (hb : (n:ℝ) ≤ exp (log x*B))
    (ha : 0 ≤ A) {a : ℕ → ℂ} (hw : moderate A a) (j : ℕ) (η : ℝ) :
    ‖initialSum x η j a n‖ ≤ (1+A)^(B*exp j) := by
  rw [initialSum,←sum_filter]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun d _ ↦ hw d)).trans (le_trans ?_
    ((parts_bound ha hn x j).trans ?_)))
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro d hd
    exact mem_parts.mpr ⟨(mem_filter.mp hd).2,hn,(mem_filter.mp (mem_filter.mp hd).1).2⟩
  rw [←Real.rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by linarith) (above_bound hx hn hb j)

end Signs

end
end
end PolynomialVisits
