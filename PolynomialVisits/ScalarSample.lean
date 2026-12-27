module

public import PolynomialVisits.CommonLag
public import PolynomialVisits.IntegerEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading the weighted scalar levels on the finite integer sample -/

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

variable {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}
  {l₁ : Unit → (Σ i, J i) → ℤ} {T : ℝ} {i j : ℕ}

def sampled (z : Plans J L M B) (i : I) := (z i).1

theorem Coupling.path_uniform :
    Equiprobable G.pathLaw sampled (cells P s v₀ N L M) := by
  constructor
  · rw [ae_iff,←measureReal_eq_zero_iff]
    change G.pathLaw.real {z | sampled z ∉ cells P s v₀ N L M} = 0
    rw [G.path_mass,←G.coupled_measure]
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp G.uniform.1
  intro x hx
  rw [G.path_mass,←G.coupled_measure]
  exact G.uniform.2 x hx

def scalarLevel (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (L B t : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ))
    (x : I → ℕ) :=
  φ (vectors P s L B t m x) ()

def scalarMean (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (E : Finset (I → ℕ)) (L B t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (F : (I → ℕ) → ℂ) (k : ℤ) :=
  sampleMean E (fun x ↦ if scalarLevel P s L B t m φ x = k then F x else 0)

def scalarMass (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (E : Finset (I → ℕ)) (L B t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (k : ℤ) :=
  (∑ x ∈ E, if scalarLevel P s L B t m φ x = k then (1:ℝ) else 0) / E.card

theorem Coupling.path_mean (hL : 0 < L) (hi : T+i ≤ M) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (F : (I → ℕ) → ℂ) (k : ℕ → ℤ) :
    Short.line G.pathLaw (F ∘ sampled) (scalarPath P s L M B T m φ true) k i =
      scalarMean P s (cells P s v₀ N L M) L B (T+i) m φ F (k i) := by
  have he (z : Plans J L M B) : scalarPath P s L M B T m φ true i z =
      scalarLevel P s L B (T+i) m φ (sampled z) := by
    apply congrArg (fun x ↦ φ x ())
    funext p
    exact congrFun (readCounts_eq (B := B) hL hi (P p.1) (s p.1) (m p.1) (sampled z p.1)) p.2
  rw [Short.line,G.path_uniform.weighted F (Y := scalarPath P s L M B T m φ true i)
    (Z := scalarLevel P s L B (T+i) m φ) he]
  unfold scalarMean
  congr 1
  funext x
  split_ifs <;> rfl

theorem Coupling.path_level (hL : 0 < L) (hi : T+i ≤ M) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (k : ℤ) :
    hitProb G.pathLaw (scalarPath P s L M B T m φ true i) k =
      scalarMass P s (cells P s v₀ N L M) L B (T+i) m φ k := by
  rw [hitProb,G.path_mass]
  unfold scalarPath scalarMass scalarLevel
  rw [G.integer_event hL hi m φ (fun y ↦ y () = k)]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> rfl

end Blocks

end
end
end PolynomialVisits
