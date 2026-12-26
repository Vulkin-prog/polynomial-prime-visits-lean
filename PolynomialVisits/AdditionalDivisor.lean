module

public import PolynomialVisits.CellSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The optional divisibility condition in Lemma 2.1 -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}

variable {W : Finset ℕ}

theorem cost_pos (hp : ∀ p ∈ W, p.Prime) (v : ℕ → ι → ℕ) :
    0 < cost W v := prod_pos fun p h ↦ pow_pos (hp p h).pos _

theorem cost_factor (hp : ∀ p ∈ W, p.Prime) (h : p ∈ W) :
    (cost W v).factorization p = high (v p) := by
  rw [cost,Nat.factorization_prod_apply (fun q h ↦ pow_ne_zero _ (hp q h).ne_zero),
    sum_eq_single_of_mem p h]
  · simp [Nat.factorization_pow,(hp p h).factorization]
  intro q hq hn
  simp [Nat.factorization_pow,(hp q hq).factorization,Finsupp.single_eq_of_ne hn.symm]

theorem cost_dvd (hp : ∀ p ∈ W, p.Prime) (hd : d ≠ 0) (hs : d.primeFactors ⊆ W) :
    d ∣ cost W v ↔ ∀ p ∈ d.primeFactors, d.factorization p ≤ high (v p) := by
  rw [←Nat.factorization_prime_le_iff_dvd hd (cost_pos hp v).ne']
  refine ⟨fun h p hm ↦ (h p (hp p (hs hm))).trans_eq (cost_factor hp (hs hm)),?_⟩
  intro h p hpr
  by_cases hh : p ∣ d
  · have hm := Nat.mem_primeFactors.mpr ⟨hpr,hh,hd⟩
    exact (h p hm).trans_eq (cost_factor hp (hs hm)).symm
  simp [Nat.factorization_eq_zero_of_not_dvd hh]

def extra {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (d z : ℕ) :=
  ∏ p ∈ d.primeFactors, flag (AtLeast P s p (d.factorization p) z)

def extraMass {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (d : ℕ) :=
  ∏ p ∈ d.primeFactors, upperMass P s p (d.factorization p)

theorem extra_eq (hp : ∀ p ∈ W, p.Prime) (hd : d ≠ 0) (hs : d.primeFactors ⊆ W)
    (hz : Good P s z) :
    extra P s d z = flag (d ∣ cost W (order P s z)) := by
  rw [extra,prod_flag,cost_dvd hp hd hs]
  apply congrArg flag
  refine propext (forall_congr' fun p ↦ forall_congr' fun h ↦ ?_)
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp h
  exact atLeast_iff h₁ hz ((h₁.dvd_iff_one_le_factorization hd).mp h₂)

omit [Fintype ι] in
theorem extra_period (P : ι → ℤ[X]) (s : ι → ℤ) (hd : d ≠ 0) :
    Period d (extra P s d) ∧ density d (extra P s d) = extraMass P s d := by
  have hp (p) (h : p ∈ d.primeFactors) := (Nat.mem_primeFactors.mp h).1
  have h := Period.product (d := fun p ↦ p ^ d.factorization p)
    (u := fun p z ↦ flag (AtLeast P s p (d.factorization p) z)) (S := d.primeFactors)
    (fun p h ↦ upper_period (hp p h).pos P s _)
    (fun p h q k hn ↦ (((Nat.coprime_primes (hp _ h) (hp _ k)).mpr hn).pow_left _).pow_right _)
  rw [← Nat.prod_primeFactors_pow_factorization hd] at h
  exact h

omit [Fintype ι] in
theorem RootLimit.divisor (H : RootLimit P C) (s : ι → ℤ) (hd : d ≠ 0) :
    extraMass P s d ≤ C^d.primeFactors.card / d := by
  have he (p) (h : p ∈ d.primeFactors) : upperMass P s p (d.factorization p) ≤
      C / (p:ℝ)^(d.factorization p) := by
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp h
    exact H.bound s h₁ ((h₁.dvd_iff_one_le_factorization hd).mp h₂)
  have hl := prod_le_prod₀ (fun p h ↦
    (upper_period (Nat.mem_primeFactors.mp h).1.pos P s _).density_nonneg) he
  rw [prod_div_distrib,prod_const] at hl
  have hf : ∏ p ∈ d.primeFactors, (p:ℝ)^d.factorization p = d := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hd).symm
  rw [hf] at hl
  exact hl

theorem Scale.divisor_cell (h : Scale P C σ L K) (hn : exp (σ*L) ≤ (N:ℝ))
    (hu : sieveThreshold C (σ/2000) ≤ u₀)
    (hl : u₀ ≤ L / log L)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (hv : (cost T v:ℝ) ≤ exp (σ*L/50))
    (hw : ∀ p ∈ W, p.Prime) (hw' : Disjoint T W)
    (hd : d ≠ 0) (hs : d.primeFactors ⊆ W) (hd' : (d:ℝ) ≤ exp (σ*L/4))
    (s : ι → ℤ) :
    |average (sample P s N) (fun z ↦ flag (d ∣ cost W (order P s z) ∧
        ∀ p ∈ T, order P s z p = v p)) - extraMass P s d * model P s T v| ≤
      11 * loss (σ/2000) u₀ * (extraMass P s d * model P s T v) := by
  have hc : ∀ p ∈ T, d.Coprime p := by
    intro p hm
    exact ((hp p hm).coprime_iff_not_dvd.mpr fun h ↦ disjoint_left.mp hw' hm
      (hs (Nat.mem_primeFactors.mpr ⟨hp p hm,h,hd⟩))).symm
  obtain ⟨h₁,h₂⟩ := extra_period P s hd
  have he := h.cell_sieve hn hu hl hp hb hv h₁ hc hd' s
  rw [h₂] at he
  convert he using 3
  unfold average
  congr 1
  refine sum_congr rfl fun z hz ↦ ?_
  have hg := (mem_filter.mp hz).2
  dsimp only
  rw [extra_eq hw hd hs hg,prescribe_iff hp hg,flag_and]

end
end
end PolynomialVisits.Valuations
