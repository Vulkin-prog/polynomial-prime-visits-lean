module

public import PolynomialVisits.RemoveSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rough divisors as a box of prime exponents -/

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

def peaks (x : ℝ) (j n : ℕ) :=
  n.primeFactors.filter fun p : ℕ ↦ cutAt x j < (p:ℝ)

def parts (x : ℝ) (j n : ℕ) := n.divisors.filter (rough x j)

theorem peak_prime (hp : p ∈ peaks x j n) : p.Prime :=
  (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1

theorem mem_parts : d ∈ parts x j n ↔ d ∣ n ∧ n ≠ 0 ∧ rough x j d := by
  rw [parts,mem_filter,Nat.mem_divisors,and_assoc]

theorem part_subset (hd : d ∈ parts x j n) : d.primeFactors ⊆ peaks x j n := by
  obtain ⟨he,hn,hr⟩ := mem_parts.mp hd
  intro p hp
  obtain ⟨hp',hh,_⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp',dvd_trans hh he,hn⟩,hr p hp⟩

theorem exponents_compose (hp : ∀ p ∈ S, p.Prime) (e : S → ℕ) :
    exponents S (composePowers e) = e := by
  funext p
  rw [exponents,composePowers,Nat.factorization_prod_apply (fun (q : S) _ ↦
    pow_ne_zero _ (hp q q.2).ne_zero),sum_eq_single_of_mem p (mem_univ _)]
  · simp [Nat.factorization_pow,(hp p p.2).factorization]
  intro q _ hn
  have hh : q.val ≠ p.val := fun h ↦ hn (Subtype.ext h)
  simp [Nat.factorization_pow,(hp q q.2).factorization,Finsupp.single_eq_of_ne hh.symm]

def choices (S : Finset ℕ) (n : ℕ) :=
  Fintype.piFinset (fun p : S ↦ range (n.factorization p+1))

theorem exponents_mem (hd : d ∈ parts x j n) :
    exponents (peaks x j n) d ∈ choices (peaks x j n) n := by
  obtain ⟨he,hn,_⟩ := mem_parts.mp hd
  exact Fintype.mem_piFinset.mpr fun p ↦ mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.factorization_prime_le_iff_dvd (ne_zero_of_dvd_ne_zero hn he) hn).mpr he _
      (peak_prime p.2)))

theorem compose_mem (hn : n ≠ 0) {e : peaks x j n → ℕ}
    (he : e ∈ choices (peaks x j n) n) : composePowers e ∈ parts x j n := by
  have hp (p) (h : p ∈ peaks x j n) := peak_prime h
  have ht := compose_subset hp e
  refine mem_parts.mpr ⟨?_,hn,fun p h ↦ (mem_filter.mp (ht h)).2⟩
  refine (Nat.factorization_prime_le_iff_dvd (compose_pos hp e).ne' hn).mp fun p _ ↦ ?_
  by_cases hh : p ∈ (composePowers e).primeFactors
  · let q : peaks x j n := ⟨p,ht hh⟩
    have hu := congrFun (exponents_compose hp e) q
    exact hu.trans_le (Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp he q)))
  rw [outside_support hh]
  exact Nat.zero_le _

theorem rough_product {R : Type*} [CommSemiring R] (hn : n ≠ 0) (x : ℝ) (j : ℕ)
    (f : ℕ → R) (hf : f 0 = 1) :
    ∑ d ∈ parts x j n, (∏ p ∈ d.primeFactors, f (d.factorization p)) =
    ∏ p ∈ peaks x j n, ∑ k ∈ range (n.factorization p+1), f k := by
  rw [prod_subtype (peaks x j n) (p := (· ∈ peaks x j n)) (fun _ ↦ Iff.rfl),
    prod_univ_sum (fun p : peaks x j n ↦ range (n.factorization p+1)) (fun _ k ↦ f k)]
  refine sum_bij' (fun d _ ↦ exponents (peaks x j n) d) (fun e _ ↦ composePowers e)
    (fun d h ↦ exponents_mem h) (fun _ h ↦ compose_mem hn h)
    (fun d h ↦ compose_eq (ne_zero_of_dvd_ne_zero hn (mem_parts.mp h).1) (part_subset h))
    (fun e _ ↦ exponents_compose (fun _ h ↦ peak_prime h) e) ?_
  intro d h
  rw [prod_subset (part_subset h) (f := fun p ↦ f (d.factorization p))
    (fun p _ hp ↦ by rw [outside_support hp,hf])]
  exact prod_subtype (peaks x j n) (p := (· ∈ peaks x j n)) (fun _ ↦ Iff.rfl)
    (fun p ↦ f (d.factorization p))

end Signs

end
end
end PolynomialVisits
