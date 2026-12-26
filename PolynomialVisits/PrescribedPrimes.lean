module

public import PolynomialVisits.ValuationPeriods
public import PolynomialVisits.SieveResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A complete valuation prescription and an independent periodic restriction -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}

def cost (T : Finset ℕ) (v : ℕ → ι → ℕ) := ∏ p ∈ T, p ^ high (v p)

def modulus (T : Finset ℕ) (v : ℕ → ι → ℕ) := ∏ p ∈ T, p ^ (high (v p) + 1)

def prescribe {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (T : Finset ℕ)
    (v : ℕ → ι → ℕ) (z : ℕ) :=
  ∏ p ∈ T, flag (Cell P s p (v p) z)

def model (P : ι → ℤ[X]) (s : ι → ℤ) (T : Finset ℕ) (v : ℕ → ι → ℕ) :=
  ∏ p ∈ T, exactMass P s p (v p)

omit [Fintype ι] in
theorem prescribe_iff (hp : ∀ p ∈ T, p.Prime) (hz : Good P s z) :
    prescribe P s T v z = flag (∀ p ∈ T, order P s z p = v p) := by
  rw [prescribe,prod_flag]
  exact congrArg flag (propext (forall_congr' fun p ↦ forall_congr' fun h ↦
    cell_iff (hp p h) hz))

theorem prescribed_crt (hp : ∀ p ∈ T, p.Prime) (hf : Period d f)
    (hd : ∀ p ∈ T, Nat.Coprime d p) (P : ι → ℤ[X]) (s : ι → ℤ)
    (v : ℕ → ι → ℕ) :
    Period (d * modulus T v) (fun z ↦ f z * prescribe P s T v z) ∧
    density (d * modulus T v) (fun z ↦ f z * prescribe P s T v z) =
      density d f * model P s T v := by
  obtain ⟨h₁,h₂⟩ := Period.product (d := fun p ↦ p ^ (high (v p)+1))
    (u := fun p z ↦ flag (Cell P s p (v p) z)) (S := T)
    (fun p h ↦ exact_period (hp p h).pos P s _)
    (fun p h q k hn ↦ (((Nat.coprime_primes (hp _ h) (hp _ k)).mpr hn).pow_left _).pow_right _)
  have hc : Nat.Coprime d (modulus T v) := Nat.coprime_prod_right_iff.mpr
    fun p h ↦ (hd p h).pow_right _
  exact ⟨hf.mul h₁,(hf.crt h₁ hc).trans (congrArg (density d f * ·) h₂)⟩

def forced (T : Finset ℕ) (v : ℕ → ι → ℕ) (K : ℕ) :=
  T.filter (fun p ↦ p ≤ K ∨ 0 < high (v p))

def smallModulus (K : ℕ) := ∏ p ∈ K.primesLE, p

theorem forced_modulus (hp : ∀ p ∈ T, p.Prime) (v : ℕ → ι → ℕ) (K : ℕ) :
    modulus (forced T v K) v ≤ smallModulus K * cost T v ^ 2 := by
  let R := forced T v K
  have hs : R ⊆ T := filter_subset _ _
  have hx : ∏ p ∈ R, (if p ≤ K then p else 1) ≤ smallModulus K := by
    rw [←prod_filter]
    refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun _ _ ↦ Nat.zero_le _)
      (fun p h _ ↦ (Nat.mem_primesLE.mp h).2.pos)
    exact fun p h ↦ Nat.mem_primesLE.mpr
      ⟨(mem_filter.mp h).2,hp p (hs (mem_filter.mp h).1)⟩
  have hu : ∏ p ∈ R, (p^high (v p))^2 ≤ cost T v ^ 2 := by
    rw [prod_pow,cost]
    exact Nat.pow_le_pow_left (prod_le_prod_of_subset_of_one_le₀ hs
      (fun _ _ ↦ Nat.zero_le _) (fun p h _ ↦ Nat.one_le_pow _ _ (hp p h).pos)) _
  refine le_trans ?_ (Nat.mul_le_mul hx hu)
  rw [←prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) ?_
  intro p h
  have ht := (hp p (hs h)).pos
  rw [←pow_mul]
  split_ifs with hk
  · rw [mul_comm p,←pow_succ]
    exact Nat.pow_le_pow_right ht (by omega)
  · have hq := (mem_filter.mp h).2.resolve_left hk
    rw [one_mul]
    exact Nat.pow_le_pow_right ht (by omega)

end
end
end PolynomialVisits.Valuations
