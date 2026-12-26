module

public import PolynomialVisits.BlockWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Errors relative to the diffusion profile on a finite sample of tuples -/

namespace PolynomialVisits.Blocks
open Finset Filter Real Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
  (hg : grid S n M α) (he : admissible P s S A L α)
variable (G : Coupling P s v₀ N L M B)
variable [DecidableEq I] [∀ i, DecidableEq (J i)]
variable [DecidableEq κ] {l : κ → (Σ i, J i) → ℤ}
    (hφ : Function.Surjective φ) (hl : Lifts φ l)
    (hκ : 0 < Fintype.card κ)
    (ht : 1 ≤ t) (ht' : t ≤ M)

def proportion (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (E : Finset (I → ℕ))
    (L B t : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (k : κ → ℤ) :=
  (∑ x ∈ E, if φ (vectors P s L B t m x) = k then (1:ℝ) else 0) / E.card

def gapAt (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (E : Finset (I → ℕ))
    (L B α : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :=
  atomScale (Fintype.card κ) j * proportion P s E L B (j+α) m φ k -
    normalProfile φ (slopes P) j k

def gapTest (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (E : Finset (I → ℕ))
    (L B α : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (f : (I → ℕ) → ℂ) (j : ℕ) (k : κ → ℤ) :=
  (atomScale (Fintype.card κ) j : ℂ) *
    sampleMean E (fun x ↦ if φ (vectors P s L B (j+α) m x) = k then f x else 0) -
    (normalProfile φ (slopes P) j k : ℂ) * sampleMean E f

def LocalOn (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (E : Finset (I → ℕ))
    (L B α : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (S : Finset ℕ) (Q R : ℝ) :=
  (∑ j ∈ S, inverseScale (Fintype.card κ) j *
    (⨆ k, |gapAt P s E L B α m φ j k|^2) ≤ Q) ∧
  ∀ f : (I → ℕ) → ℂ, (∀ a ∈ E, ‖f a‖ ≤ 1) →
    ∑ j ∈ S, visitWeight (Fintype.card κ) j *
      (⨆ k, ‖gapTest P s E L B α m φ f j k‖^2) ≤ R

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem Coupling.proportion (hL : 0 < L) (h : (j:ℝ)+α ≤ M)
    (m : ∀ i, J i → Bool) (k : κ → ℤ) :
    G.measure.real {z | φ (actuals P s L M B α m j z) = k} =
      proportion P s (cells P s v₀ N L M) L B (j+α) m φ k := by
  refine (G.uniform.frequency (Z := fun x ↦ φ (vectors P s L B (j+α) m x))
    (fun z ↦ congrArg φ (actuals_eq (B := B) hL h m z)) k).trans ?_
  unfold Blocks.proportion
  congr 1
  apply sum_congr rfl
  intro x _
  congr 1

theorem Coupling.gap (hL : 0 < L) (h : (j:ℝ)+α ≤ M) (m : ∀ i, J i → Bool) :
    gapAt P s (cells P s v₀ N L M) L B α m φ j =
      localDifference G.measure (actuals P s L M B α m) (slopes P) φ j := by
  funext k
  rw [localDifference,gapAt,G.proportion hL h]

theorem Coupling.tested (hL : 0 < L) (h : (j:ℝ)+α ≤ M)
    (m : ∀ i, J i → Bool) (f : (I → ℕ) → ℂ) :
    gapTest P s (cells P s v₀ N L M) L B α m φ f j =
      localWeighted G.measure (f ∘ integers) (actuals P s L M B α m) (slopes P) φ j := by
  funext k
  have hh (z) : (φ ∘ actuals P s L M B α m j) z =
      φ (vectors P s L B (j+α) m (integers z)) := congrArg φ (actuals_eq hL h m z)
  rw [localWeighted,gapTest,G.uniform.weighted f (Z := fun x ↦ φ (vectors P s L B (j+α) m x)) hh,
    ←G.uniform.mean f]
  simp only [Function.comp_apply]
  congr 3
  funext x
  congr 1

end
end
end PolynomialVisits.Blocks
