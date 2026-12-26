module

public import PolynomialVisits.BlockEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint Poisson approximation on the sample of tuples -/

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

def atTime (J : I → Type*) [∀ i, Fintype (J i)] (L M B t : ℝ) :=
  mergeTime (fun i ↦ poissonAt (ι := J i) (W := observed L M B) L t)

def parameters (P : ∀ i, J i → ℤ[X]) (L B t : ℝ) :=
  joinBlocks fun i b ↦ modelRate (P i b) (exp L) B t

def exceptional (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ) :=
  inSome fun i ↦ {z : Source J L M B i | missed (P i) (s i) L M t z}

omit [Fintype I] in
/-- The exceptional set does not depend on which coordinates count multiplicity.
The formula on its complement is an equality on the integer sample itself. -/
theorem exact_at_time (hL : 0 < L) (ht : t ≤ M) (z : ∀ i, Source J L M B i)
    (hz : z ∉ exceptional P s L M B t) (m : ∀ i, J i → Bool) :
    vectors P s L B t m (integers z) = asInt (atTime J L M B t z) + offsets P s L M B m z := by
  funext p
  let i := p.1
  have hh : actual (P i) (s i) L t (m i) (z i) =
      asInt (poissonAt L t (z i)) + shift (P i) (s i) L M (m i) (z i) := by
    by_contra he
    exact hz ⟨i,m i,he⟩
  have hu := readCounts_eq (B := B) hL ht (P i) (s i) (m i) (integers z i)
  exact congrFun (hu.symm.trans hh) p.2

structure Approximation (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (v₀ : ∀ i, ℕ → J i → ℕ) (N : I → ℕ) (L M B A d Q F D : ℝ)
    (G : Coupling P s v₀ N L M B) : Prop where
  sample : Equiprobable G.measure integers (cells P s v₀ N L M)
  process : ∀ t ≤ M, HasLaw (atTime J L M B t)
    (Measure.pi (fun p ↦ poissonMeasure (parameters P L B t p))) G.measure
  increments : ∀ (n : ℕ) (u w : Fin n → ℝ), (Pairwise fun i j ↦ w i ≤ u j ∨ w j ≤ u i) →
    iIndepFun (fun i z ↦ atTime J L M B (w i) z - atTime J L M B (u i) z) G.measure
  rates : ∀ t ∈ Set.Icc (1:ℝ) M, LinearRange (slopes P) (parameters P L B t) t (ceiling P) F
  shiftlaw : ∀ m x, G.measure.real {z | offsets P s L M B m z = x} ≤ Q * loss d (radius x)
  exact_sample : ∀ t ≤ M, ∀ z ∉ exceptional P s L M B t, ∀ m,
    vectors P s L B t m (integers z) = asInt (atTime J L M B t z) + offsets P s L M B m z
  large : ∀ t ∈ Set.Icc (1:ℝ) M, L^2 ≤ cutAt (exp L) t →
    G.measure.real (exceptional P s L M B t) ≤ Q * (normalLoss d t + 1/L)
  shifterr : ∀ (α : ℝ) (S : Finset ℕ), 0 ≤ α →
    (∀ j ∈ S, 1 ≤ j + α ∧ (j:ℝ) + α ≤ M ∧ eligible P s A L (j+α)) →
    ∑ j ∈ S, √(G.measure.real (exceptional P s L M B (j+α))) ≤ D

def penalty (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B A : ℝ) (i : I) :=
  approximationCost (J i) (c.roots i) σ B (max (c.carriers i) A)

include D in
omit [Fintype I] in
theorem Prepared.single (A : ℝ) (i : I) :
    Valuations.Approximation (P i) (s i) (cell (P i) (s i) (v₀ i) (N i) L M)
      L M B A (tailRate (J i) σ B) (penalty J c σ B A i) (c.rates i)
      (shiftCost (J i) (c.roots i) σ B (max (c.carriers i) A)) (G.counts i) :=
  (D.data i).approximation (G.counts i) (D.samples i).bounded (D.samples i).cutoff (D.constants i) A

end
end
end PolynomialVisits.Blocks
