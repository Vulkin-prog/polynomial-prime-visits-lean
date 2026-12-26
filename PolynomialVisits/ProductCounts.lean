module

public import PolynomialVisits.ProductIndependence
public import PolynomialVisits.Observations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining Poisson increments and their affine time estimates -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

universe u v w z

variable {I : Type z} [Fintype I] {Ω : I → Type w}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

variable {J : I → Type u} [∀ i, Fintype (J i)]
  {β : Type v} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {κ : Type*} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
open ProbabilityTheory

variable {r : ∀ i, J i → ℕ → ℝ≥0} {N : ∀ i, J i → ℕ → Ω i → ℕ}
  {U : ∀ i, Ω i → J i → ℤ} {Z : ∀ i, ℕ → Ω i → J i → ℤ}
  {L M h : ℕ} {S : Finset ℕ} {C D B : I → ℝ}
  {b : ∀ i, J i → ℝ} {F H δ : ℝ}

def joinProcess (N : ∀ i, J i → ℕ → Ω i → ℕ) (p : Σ i, J i) (j : ℕ) (x : ∀ i, Ω i) :=
  N p.1 p.2 j (x p.1)

theorem join_counts (h : ∀ i, Counts (μ i) (r i) (N i) L M) :
    Counts (Measure.pi μ) (joinBlocks r) (joinProcess N) L M := by
  refine ⟨fun p j hj ↦ ?_,fun p j k hj hk hjk ↦ ?_,fun j k hj hk hjk ↦ ?_⟩
  · exact ((h p.1).law p.2 j hj).comp (measurePreserving_eval μ p.1).hasLaw
  · obtain ⟨Y,_,hy,he⟩ := (h p.1).inc p.2 j k hj hk hjk
    refine ⟨fun z ↦ Y (z p.1),Measurable.of_discrete.aemeasurable,block_pair hy,?_⟩
    exact (measurePreserving_eval μ p.1).quasiMeasurePreserving.ae he
  · exact blocks_independent
      (f := fun i a x ↦ (N i a j x,N i a k x)) (fun i ↦ (h i).coords j k hj hk hjk)

theorem product_observations
    (ho : ∀ i, Observations (μ i) (r i) (N i) L M S (b i) (B i) (D i))
    (hl : 1 ≤ L) (hs : S ⊆ Icc L M) (hF : 0 ≤ F) (hb : ∀ i, B i ≤ H) (hd : ∀ i, D i ≤ F) :
    Observations (Measure.pi μ) (joinBlocks r) (joinProcess N) L M S (joinBlocks b) H F := by
  refine ⟨join_counts (fun i ↦ (ho i).model),hs,
    fun _ _ _ ↦ Measurable.of_discrete,fun j hj ↦ ?_⟩
  refine ⟨by exact_mod_cast hl.trans (mem_Icc.mp (hs hj)).1,hF,fun p ↦ ((ho p.1).linear j hj).slope p.2,
    fun p ↦ (((ho p.1).linear j hj).bound p.2).trans (hb p.1),
    fun p ↦ (((ho p.1).linear j hj).close p.2).trans (hd p.1)⟩

end
end
end PolynomialVisits
