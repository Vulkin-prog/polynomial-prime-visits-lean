module

public import PolynomialVisits.PrescribedPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating exact powers and zero prescriptions in the same family -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}

structure RootLimit {ι : Type*} (P : ι → ℤ[X]) (C : ℝ) : Prop where
  pos : 0 ≤ C
  bound : ∀ (s : ι → ℤ) {p k : ℕ}, p.Prime → 0 < k → upperMass P s p k ≤ C / (p:ℝ)^k

theorem limit_exists (h : Family P) : ∃ C, RootLimit P C := by
  obtain ⟨C,hC,hc⟩ := h.upper_bound
  exact ⟨C,hC,hc⟩

def skipped (T : Finset ℕ) (v : ℕ → ι → ℕ) (K : ℕ) :=
  T \ forced T v K

theorem skipped_props (h : p ∈ skipped T v K) :
    p ∈ T ∧ K < p ∧ v p = 0 := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
  have hn : ¬ (p ≤ K ∨ 0 < high (v p)) := fun hu ↦ h₂ (mem_filter.mpr ⟨h₁,hu⟩)
  exact ⟨h₁,by omega,high_zero.mp (by omega)⟩

def localHit {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (z p : ℕ) :=
  flag (AtLeast P s p 1 z)

def localProb {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) := upperMass P s p 1

omit [Fintype ι] in
theorem RootLimit.first (H : RootLimit P C) (s : ι → ℤ) (hp : p.Prime) :
    localProb P s p ≤ C * (p:ℝ)⁻¹ := by
  simpa [localProb,div_eq_mul_inv] using H.bound s hp (show 0 < 1 by decide)

theorem RootLimit.system (H : RootLimit P C) (hk : 2*C ≤ K)
    (hp : ∀ p ∈ T, p.Prime) (hd : ∀ p ∈ T, Nat.Coprime d p) (v : ℕ → ι → ℕ)
    (s : ι → ℤ) :
    Relative.System (skipped T v K) (d * modulus (forced T v K) v)
      (localHit P s) (localProb P s) := by
  have h₀ (p) (h : p ∈ skipped T v K) := hp p (skipped_props h).1
  refine ⟨h₀,?_,?_,fun _ _ _ ↦ (flag_bounds _).2,?_,?_⟩
  · intro p h
    refine (hd p (skipped_props h).1).mul_left (Nat.coprime_prod_left_iff.mpr ?_)
    intro q hq
    have hn : q ≠ p := fun e ↦ (Finset.mem_sdiff.mp h).2 (e ▸ hq)
    exact ((Nat.coprime_primes (hp _ (mem_filter.mp hq).1) (h₀ p h)).mpr hn).pow_left _
  · intro p h
    simpa only [pow_one,localHit] using upper_period (h₀ p h).pos P s 1
  · intro p _
    simp [localProb,localHit,upperMass]
  · intro p h
    refine (H.first s (h₀ p h)).trans ?_
    have hl := hk.trans (Nat.cast_le.mpr (skipped_props h).2.1.le)
    rw [←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr (h₀ p h).pos)]
    linarith

theorem split_prescription (P : ι → ℤ[X]) (s : ι → ℤ) (T : Finset ℕ)
    (v : ℕ → ι → ℕ) (K z : ℕ) :
    prescribe P s (forced T v K) v z * avoid (skipped T v K) (localHit P s z) =
      prescribe P s T v z := by
  rw [prescribe,avoid,prescribe]
  have h₀ : forced T v K ⊆ T := filter_subset _ _
  conv_rhs => rw [←prod_sdiff h₀,mul_comm]
  refine congrArg (_ * ·) (prod_congr rfl fun p hp ↦ ?_)
  rw [(skipped_props hp).2.2,cell_zero,flag_not]
  rfl

theorem split_model (P : ι → ℤ[X]) (s : ι → ℤ) (hp : ∀ p ∈ T, p.Prime)
    (v : ℕ → ι → ℕ) (K : ℕ) :
    model P s (forced T v K) v * avoid (skipped T v K) (localProb P s) = model P s T v := by
  rw [model,avoid,model]
  have h₀ : forced T v K ⊆ T := filter_subset _ _
  conv_rhs => rw [←prod_sdiff h₀,mul_comm]
  refine congrArg (_ * ·) (prod_congr rfl fun p h ↦ ?_)
  rw [(skipped_props h).2.2,exact_zero P s (hp p (skipped_props h).1).pos]
  rfl

end
end
end PolynomialVisits.Valuations
