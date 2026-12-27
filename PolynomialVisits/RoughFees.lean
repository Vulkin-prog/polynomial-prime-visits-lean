module

public import PolynomialVisits.RoughDivisor
public import PolynomialVisits.DivisorEuler
public import PolynomialVisits.PrimeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Euler product for the aggregate cost of rough divisors -/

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

def exponents (S : Finset ℕ) (d : ℕ) (p : S) := d.factorization p

theorem outside_support (h : p ∉ d.primeFactors) : d.factorization p = 0 := by
  simpa only [Nat.support_factorization] using
    (Finsupp.notMem_support_iff.mp (show p ∉ d.factorization.support by simpa using h))

theorem compose_eq (hd : d ≠ 0) (hh : d.primeFactors ⊆ S) :
    composePowers (exponents S d) = d := by
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hd).symm
  rw [prod_subset hh (f := fun p ↦ p ^ d.factorization p)
    (fun p _ hp ↦ by rw [outside_support hp,pow_zero])]
  exact (prod_subtype S (p := (· ∈ S)) (fun _ ↦ Iff.rfl) (fun p ↦ p ^ d.factorization p)).symm

theorem factor_count (hh : d.primeFactors ⊆ S) :
    (∑ p : S, exponents S d p) = cardFactors d := by
  rw [cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,
    sum_subset hh (f := fun p ↦ d.factorization p) (fun p _ hp ↦ outside_support hp)]
  exact (sum_subtype S (p := (· ∈ S)) (fun _ ↦ Iff.rfl) (fun p ↦ d.factorization p)).symm

theorem charge_eq (ha : 0 < A) (hh : d.primeFactors ⊆ S) :
    exp (chargeList (log A) 0 (exponents S d)) = A ^ cardFactors d := by
  simp only [chargeList,premium,ite_self,add_zero,←mul_sum,←Nat.cast_sum,factor_count hh]
  rw [mul_comm,exp_natCast_mul,exp_log ha]

theorem fees (ha : 0 < A) (hc : 0 ≤ C) (hp : ∀ p ∈ S, p.Prime)
    (hb : ∀ p ∈ S, 2*A ≤ p) (hd : ∀ d ∈ E, d ≠ 0) (hs : ∀ d ∈ E, d.primeFactors ⊆ S) :
    ∑ d ∈ E, A^cardFactors d * fee C d ≤
    exp (eulerCost C (log A) 0 (1/2) * ∑ p ∈ S, (p:ℝ)⁻¹) := by
  have he : Set.InjOn (exponents S) (↑E) := by
    intro i hi j hj h
    exact (compose_eq (hd i hi) (hs i hi)).symm.trans
      ((congrArg composePowers h).trans (compose_eq (hd j hj) (hs j hj)))
  have ht (p) (h : p ∈ S) : exp (log A) / p ≤ 1/2 := by
    rw [exp_log ha,div_le_iff₀ (Nat.cast_pos.mpr (hp p h).pos)]
    linarith [hb p h]
  refine le_trans ?_ (divisor_euler hp hc (by norm_num : (1:ℝ)/2 < 1) ht 0 (E.image (exponents S)))
  rw [sum_image he]
  exact le_of_eq (sum_congr rfl fun d hb ↦ by
    rw [compose_eq (hd d hb) (hs d hb),charge_eq ha (hs d hb),fee])

def initial (x η : ℝ) (j : ℕ) :=
  (Icc 1 ⌊x^(1-η)⌋₊).filter (rough x j)

theorem mem_initial (hx : 0 < x) :
    d ∈ initial x η j ↔ 0 < d ∧ (d:ℝ) ≤ x^(1-η) ∧ rough x j d := by
  rw [initial,mem_filter,mem_Icc,Nat.le_floor_iff (by positivity : 0 ≤ x^(1-η)),and_assoc]
  rfl

theorem initial_subset (hx : 1 < x) (hη : 0 < η) (hd : d ∈ initial x η j) :
    d.primeFactors ⊆ observed (log x) j 1 := by
  intro p hp
  have hx' := zero_lt_one.trans hx
  obtain ⟨he,hb,hr⟩ := (mem_initial hx').mp hd
  rw [mem_observed,mul_one,exp_log hx']
  refine ⟨(Nat.mem_primeFactors.mp hp).1,hr p hp,?_⟩
  have hh := Nat.le_of_dvd he (Nat.mem_primeFactors.mp hp).2.1
  exact (Nat.cast_le.mpr hh).trans (hb.trans ((rpow_le_rpow_of_exponent_le hx.le
    (show 1-η ≤ 1 by linarith)).trans_eq (rpow_one x)))

theorem initial_fees (hη : 0 < η) (ha : 0 < A) (hc : 0 ≤ C) (j : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∑ d ∈ initial x η j, A^cardFactors d * fee C d ≤
      exp (eulerCost C (log A) 0 (1/2) * (8*(1+j)+4)) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),(cut_grows j).eventually (eventually_ge_atTop (2*A))]
    with x hx h
  have hx' := zero_lt_one.trans hx
  have hp : ∀ p ∈ observed (log x) j 1, p.Prime := fun p hp ↦ (mem_observed.mp hp).1
  have hu (p) (hp : p ∈ observed (log x) j 1) : 2*A ≤ p := by
    have hh := (mem_observed.mp hp).2.1
    rw [exp_log hx'] at hh
    exact h.trans hh.le
  refine (fees ha hc hp hu (fun d hd ↦ ((mem_initial hx').mp hd).1.ne')
    (fun d hd ↦ initial_subset hx hη hd)).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left (reciprocal_full (log_pos hx) le_rfl (Nat.cast_nonneg _))
    (eulerCost_nonneg hc (by norm_num) _ _)

end Signs

end
end
end PolynomialVisits
