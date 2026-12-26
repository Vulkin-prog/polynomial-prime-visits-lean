module

public import PolynomialVisits.BlockStein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed finite sample law and its centered comparison -/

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

def density (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (E : Finset (I → ℕ))
    (L B α : ℝ) (m : ∀ i, J i → Bool) (f : (I → ℕ) → ℂ) (j : ℕ) (x : (Σ i, J i) → ℤ) :=
  sampleMean E (fun y ↦ if vectors P s L B (j+α) m y = x then f y else 0)

def discrepancyAt (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (E : Finset (I → ℕ))
    (L B α : ℝ) (m : ∀ i, J i → Bool) (f : (I → ℕ) → ℂ) (j : ℕ) (x : (Σ i, J i) → ℤ) :=
  density P s E L B α m f j x - sampleMean E f * qC (targets P j) x

include D hg in
theorem Prepared.density (m : ∀ i, J i → Bool) (f : (I → ℕ) → ℂ) (hj : j ∈ S) :
    weightedLaw G.measure (f ∘ integers) (actuals P s L M B α m j) =
      density P s (cells P s v₀ N L M) L B α m f j := by
  funext x
  rw [Blocks.density,G.uniform.weighted f (Z := vectors P s L B (j+α) m)
    (actuals_eq (zero_lt_one.trans_le D.length) (hg.time hj) m)]
  congr 1
  funext y
  congr 1

include D hg in
theorem Prepared.deviation (m : ∀ i, J i → Bool) (f : (I → ℕ) → ℂ) (hj : j ∈ S) :
    deviation G.measure (actuals P s L M B α m) (targets P) (f ∘ integers) j =
      discrepancyAt P s (cells P s v₀ N L M) L B α m f j := by
  funext x
  rw [PolynomialVisits.deviation,discrepancyAt,D.density hg G m f hj,←G.uniform.mean f]
  rfl

variable [DecidableEq I] [∀ i, DecidableEq (J i)]

def SteinOn (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (E : Finset (I → ℕ)) (L B α : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (S : Finset ℕ) (Q R : ℝ) :=
  ∀ f : (I → ℕ) → ℂ, (∀ a ∈ E, ‖f a‖ ≤ 1) → ∀ i : Σ i, J i,
    let Δ := fun j ↦ delta i (discrepancyAt P s E L B α m f j)
    let D' := fun j ↦ stein i (targets P j i) (density P s E L B α m f j)
    (∀ j ∈ S, Summable (Δ j) ∧ Summable (D' j)) ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (Δ j)) ≤ Q ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (D' j)) ≤ R

variable {K R : ℝ} (hk : 0 ≤ K) (hp : PeakBound P H σ B c φ K)
    (hq : PoissonBounds φ (ceiling P) (allowance P c) R)

include D hg he hp hk hq in
theorem Prepared.stein_law (m : ∀ i, J i → Bool) :
    SteinOn P s (cells P s v₀ N L M) L B α m φ S
      (differenceCost P κ c σ B A K R) (steinCost P κ c σ B A K R) := by
  obtain ⟨G'⟩ := D.coupling
  intro f h' i
  have hh := D.stein_comparison hg he G' hk hp hq m (G'.uniform.test f h') i
  dsimp only at hh ⊢
  refine ⟨fun j h ↦ ?_,le_trans (le_of_eq (sum_congr rfl ?_)) hh.2.1,
    le_trans (le_of_eq (sum_congr rfl ?_)) hh.2.2⟩
  · rw [←D.deviation hg G' m f h,←D.density hg G' m f h]
    exact hh.1 j h
  · intro j h
    rw [D.deviation hg G' m f h]
  · intro j h
    rw [D.density hg G' m f h]

end
end
end PolynomialVisits.Blocks
