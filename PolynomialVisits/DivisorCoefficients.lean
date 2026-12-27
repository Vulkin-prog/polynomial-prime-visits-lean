module

public import PolynomialVisits.RoughPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact polynomial for a prescribed number of large factors -/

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

def increment : ℕ → ℂ[X]
  | 0 => 1
  | k+1 => X^(k+1)-X^k

theorem increment_sum (n : ℕ) :
    ∑ k ∈ range (n+1), increment k = X^n := by
  rw [sum_range_succ']
  simp only [increment,sum_range_sub (fun k ↦ (X:ℂ[X])^k),pow_zero,sub_add_cancel]

def profilePolynomial (d : ℕ) : ℂ[X] :=
  X^(cardFactors d-cardDistinctFactors d)*(X-1)^cardDistinctFactors d

def divisorCoeff (k d : ℕ) := (profilePolynomial d).coeff k

theorem factor_split (d : ℕ) :
    (∑ p ∈ d.primeFactors, (d.factorization p-1)) + cardDistinctFactors d = cardFactors d := by
  rw [cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,
    cardDistinctFactors_eq_card_primeFactors,show d.primeFactors.card =
      ∑ _p ∈ d.primeFactors, (1:ℕ) by simp]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ Nat.sub_add_cancel ?_
  obtain ⟨hp,he,hd⟩ := Nat.mem_primeFactors.mp hp
  exact (hp.dvd_iff_one_le_factorization hd).mp he

theorem profile_product (d : ℕ) :
    (∏ p ∈ d.primeFactors, increment (d.factorization p)) = profilePolynomial d := by
  have he (p) (hp : p ∈ d.primeFactors) :
      increment (d.factorization p) = X^(d.factorization p-1)*(X-1) := by
    obtain ⟨hp,he,hd⟩ := Nat.mem_primeFactors.mp hp
    have hh := (hp.dvd_iff_one_le_factorization hd).mp he
    rw [mul_sub,mul_one,←pow_succ]
    exact (congrArg increment (Nat.sub_add_cancel hh)).symm
  rw [prod_congr rfl he,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,profilePolynomial]
  have hi := factor_split d
  rw [←hi,Nat.add_sub_cancel,cardDistinctFactors_eq_card_primeFactors]

theorem level_sum (hn : n ≠ 0) (x : ℝ) (j k : ℕ) :
    ∑ d ∈ parts x j n, divisorCoeff k d = if above x j n = k then 1 else 0 := by
  have h := rough_product hn x j increment rfl
  simp only [profile_product,increment_sum,prod_pow_eq_pow_sum] at h
  have he := congrArg (lcoeff ℂ k) h
  rw [map_sum,lcoeff_apply,coeff_X_pow] at he
  simp only [lcoeff_apply] at he
  unfold divisorCoeff
  rw [he]
  change (if k = above x j n then (1:ℂ) else 0) = _
  by_cases hh : k = above x j n
  · simp [hh]
  simp [hh,Ne.symm hh]

theorem binomial_coeff (m k : ℕ) :
    ‖(((X:ℂ[X])-1)^m).coeff k‖ ≤ (2:ℝ)^m := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero,coeff_one]
    split <;> simp
  | succ m ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub,pow_succ,mul_two]
    refine (norm_sub_le ..).trans (add_le_add ?_ (ih k))
    cases k with
    | zero => rw [coeff_mul_X_zero,norm_zero];positivity
    | succ k => rw [coeff_mul_X];exact ih k

theorem coeff_moderate (k : ℕ) : moderate 2 (divisorCoeff k) := by
  intro d
  rw [divisorCoeff,profilePolynomial,mul_comm,coeff_mul_X_pow']
  split
  · have hh := factor_split d
    exact (binomial_coeff _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [norm_zero]
  positivity

end Signs

end
end
end PolynomialVisits
