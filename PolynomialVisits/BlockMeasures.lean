module

public import PolynomialVisits.BlockLaplace
public import PolynomialVisits.TimeMeasures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual measure-valued law and tightness by a first moment -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations Occupation
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ]
    {l : κ → (Σ i, J i) → ℤ} {T : ℕ} {K R : ℝ}
    (hφ : Function.Surjective φ) (hl : Lifts φ l)
    (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hk : 0 ≤ K) (hp : PeakBound P H σ B c φ K)
    (hq : PoissonBounds φ (ceiling P) (2 * allowance P c) R)

variable [Nonempty I] {ι : Type*} [Fintype ι] {U : ℝ} {w : ι → ℕ → ℝ}
variable {E : Finset ℝ} {p : ι → ℝ → κ → ℝ} {y : ι → ℝ → ℝ}
    (hd₂ : Fintype.card κ = 2) (hE : Powers E) (hy : Probe y U)
variable {α' : Type*} {f : Filter α'} {z : α' → Row P H σ B κ}
    {k : α' → ι → ℕ → κ → ℤ}
    (hL : Tendsto (fun u ↦ (z u).L) f atTop) (hT : Tendsto (fun u ↦ (z u).T) f atTop)
    (hR : ∀ᶠ u in f, ∀ b, Follows E (realImage φ (slopes P)) (p b) R (k u b) (z u).T)

attribute [local instance] mass_borel mass_countable mass_metrizable
variable {g : ι → C(unitInterval,ℝ)} (hg : ∀ a t, 0 ≤ g a t)

def Row.measureVector (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (k : ι → ℕ → κ → ℤ) :=
  visits (z.process φ) k z.T (z.normalizer φ)

def Row.measureLaw (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (k : ι → ℕ → κ → ℤ) :=
  empirical z.domain (z.measureVector φ k)

section
variable {z : Row P H σ B κ} {k : ι → ℕ → κ → ℤ}

omit [Nonempty I] in
include hφ in
theorem Row.measure_test (hP : ∀ i, Family (P i)) (ht : 1 < z.T)
    (k : ι → ℕ → κ → ℤ) (x : I → ℕ) (g : ι → C(unitInterval,ℝ)) :
    sampleTest g (z.measureVector φ k x) = z.tested φ k (extendTest g) x :=
  test_visits (normalizer_pos hφ hP ht).le _ _ _ _

omit [Nonempty I] in
include hφ in
theorem Row.measure_functional (hP : ∀ i, Family (P i)) (ht : 1 < z.T)
    (hz : z.domain.Nonempty) (k : ι → ℕ → κ → ℤ) (g : ι → C(unitInterval,ℝ)) :
    functional (z.measureLaw φ k) (sampleTest g) =
      (∑ x ∈ z.domain, exp (-z.tested φ k (extendTest g) x)) / z.domain.card := by
  rw [functional,measureLaw,empirical_mean hz]
  simp only [measure_test hφ hP ht]

omit [Nonempty I] in
include hφ in
theorem Row.mean_measure (hP : ∀ i, Family (P i)) (ht : 1 < z.T)
    (hz : z.domain.Nonempty) (k : ι → ℕ → κ → ℤ) :
    (∫ x, totalMass x ∂(z.measureLaw φ k : Measure (ι → FiniteMeasure unitInterval))) =
      ∫ x, sizeOfVec x ∂(z.vectorLaw φ k : Measure (ι → ℝ)) := by
  rw [measureLaw,vectorLaw,empirical_mean hz,empirical_mean hz]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [totalMass,measure_test hφ hP ht,size_linear (in_cone hφ hP ht k x),paired_total]
  rfl

end

include hφ hd₂ hE hL hT hR in
theorem measure_mean_eventually (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ M, ∀ᶠ u in f, MeanBound totalMass M ((z u).measureLaw φ (k u)) := by
  obtain ⟨M,hm⟩ := vector_mean_eventually hφ hd₂ hE hL hT hR hP hH hσ hB
  refine ⟨M,?_⟩
  filter_upwards [domain_eventually hL hT hP hH hσ hB,hT.eventually (eventually_gt_atTop 1),hm]
    with u hu ht hb
  refine ⟨empirical_integrable _ _ _,?_⟩
  rw [Row.mean_measure hφ hP ht hu]
  exact hb.2

variable [DecidableEq ι]

include hφ hd₂ hE hL hT hR hg in
theorem measure_laplace (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun u ↦ functional ((z u).measureLaw φ (k u)) (sampleTest g)) f
      (𝓝 (transform (shapes (diffusion φ (slopes P)) p) (overlap E p) (extendTest g))) := by
  refine (curve_transform hφ hd₂ hE (extend_probe hg) hL hT hR hP hH hσ hB).congr' ?_
  filter_upwards [domain_eventually hL hT hP hH hσ hB,hT.eventually (eventually_gt_atTop 1)]
    with u hu ht
  exact (Row.measure_functional hφ hP ht hu _ _).symm

include hφ hd₂ hE hL hT hR in
/-- Joint weak convergence of the random measures in §10, including the Laplace functional
of the limiting law for every nonnegative continuous probe. -/
theorem measure_limit [f.NeBot] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ Q : ProbabilityMeasure (ι → FiniteMeasure unitInterval),
      Tendsto (fun u ↦ (z u).measureLaw φ (k u)) f (𝓝 Q) ∧
      ∀ g : ι → C(unitInterval,ℝ), (∀ a t, 0 ≤ g a t) →
        functional Q (sampleTest g) = transform (shapes (diffusion φ (slopes P)) p) (overlap E p) (extendTest g) := by
  obtain ⟨M,hm⟩ := measure_mean_eventually hφ hd₂ hE hL hT hR hP hH hσ hB
  have he (g : ι → C(unitInterval,ℝ)) (hg : ∀ a t, 0 ≤ g a t) :=
    measure_laplace hφ hd₂ hE hL hT hR hg hP hH hσ hB
  have hx : ∀ y ∈ sampleTests ι,
      ∃ s, Tendsto (fun u ↦ functional ((z u).measureLaw φ (k u)) y) f (𝓝 s) := by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨_,he g hg⟩
  obtain ⟨Q,hQ⟩ := (sample_determines ι).exists_limit hm hx
  refine ⟨Q,hQ,fun g hg ↦ ?_⟩
  have hu : sampleTest g ∈ sampleTests ι := ⟨_,hg,rfl⟩
  exact tendsto_nhds_unique ((sample_determines ι).functional_limit hu hQ) (he g hg)

end Blocks

end
end
end PolynomialVisits
