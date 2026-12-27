module

public import PolynomialVisits.SaddleInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Box estimates around the drift by finite differences -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

variable {τ w₀ d₀ C₀ : ℝ} {costs : I → ℝ} {T : Finset ℕ}
    {l : κ → (Σ i, J i) → ℤ}


variable [DecidableEq κ] (hl : Lifts φ l)
variable {K : Set (κ → ℝ)} {k k' : κ → ℤ} {V₀ C E U x₀ : ℝ}
open Matrix

def Around (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (t η : ℝ) (A : Finset (κ → ℤ)) :=
  ∀ k ∈ A, ‖t⁻¹ • toRealVec k - realImage φ (slopes P)‖ ≤ η

def SaddleControl (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (K : Set (κ → ℝ)) (U ε : ℝ) (g : (κ → ℝ) → κ → ℝ) :=
  ∀ z, ‖z-realImage φ (slopes P)‖ ≤ ε →
    velocity P φ (g z) = z ∧ g z ∈ K ∧ ‖g z‖ ≤ U * ‖z-realImage φ (slopes P)‖

variable {g : (κ → ℝ) → κ → ℝ} {η ε d : ℝ} {lo hi : κ → ℤ}
    (Z : SaddleControl P φ K U ε g) (W : WindowLaw G t m φ K E d C)

omit [DecidableEq κ] in
include Z in
theorem SaddleControl.levels (ht : 0 < t) (hu : 0 ≤ U) (hη : η ≤ ε)
    {A : Finset (κ → ℤ)} (ha : Around P φ t η A) :
    let v := fun k ↦ g (t⁻¹ • toRealVec k)
    AllSaddles P φ t K A v ∧ ∀ k ∈ A, ‖v k‖ ≤ U * η := by
  constructor
  · intro k hk
    obtain ⟨he,hk',_⟩ := Z _ ((ha k hk).trans hη)
    exact ⟨hk',by rw [Saddle,he,smul_inv_smul₀ ht.ne']⟩
  intro k hk
  exact (Z _ ((ha k hk).trans hη)).2.2.trans (mul_le_mul_of_nonneg_left (ha k hk) hu)

include W Z in
theorem WindowLaw.moderate (ht : 0 < t) (hd : 0 < d) (hc : 0 ≤ C) (h : lo ≤ hi)
    (hu : 0 ≤ U) (h₀ : 0 ≤ η) (hη : η ≤ ε) (hs : U * η ≤ 1)
    (ha : Around P φ t η (latticeBox lo hi)) :
    let v := fun k ↦ g (t⁻¹ • toRealVec k)
    let w := windowWeight P s L M B t m φ v
    |inLevels G t m φ (latticeBox lo hi) - ∑ k ∈ latticeBox lo hi, w k| ≤
      windowLoss φ C E d t (U*η) lo hi * ∑ k ∈ latticeBox lo hi, w k := by
  obtain ⟨hs₁,hs₂⟩ := Z.levels ht hu hη ha
  exact W.box G ht hd hc h hs₁ (mul_nonneg hu h₀) hs hs₂

end Blocks

end
end
end PolynomialVisits
