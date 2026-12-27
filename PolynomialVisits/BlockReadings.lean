module

public import PolynomialVisits.BlockMeasures
public import PolynomialVisits.LimitFunctional
public import PolynomialVisits.TruncatedMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All scalar probe moments of the random measures, before and after the limit -/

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
variable {Q : ProbabilityMeasure (ι → FiniteMeasure unitInterval)}
    (hw : Tendsto (fun u ↦ (z u).measureLaw φ (k u)) f (𝓝 Q))

section
variable {z : Row P H σ B κ} {k : ι → ℕ → κ → ℤ}

omit [Nonempty I] in
include hφ in
theorem Row.eval_measure (hP : ∀ i, Family (P i)) (ht : 1 < z.T)
    (k : ι → ℕ → κ → ℤ) (x : I → ℕ) (y : ι → ℝ → ℝ) :
    evalProbe y (z.measureVector φ k x) = z.tested φ k y x := by
  rw [evalProbe,measureVector,Row.tested,Occupation.combined,sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [visits,integrate_visits (normalizer_pos hφ hP ht).le]
  congr 1
  rw [countAt,countAt]
  exact sum_congr rfl fun j hj ↦ by rw [clamp_mem (instant_mem hj),readout]

omit [Nonempty I] in
include hφ in
theorem Row.eval_moment (hP : ∀ i, Family (P i)) (ht : 1 < z.T)
    (hz : z.domain.Nonempty) (k : ι → ℕ → κ → ℤ) (y : ι → ℝ → ℝ) (q : ℕ) :
    (∫ x, evalProbe y x ^ q ∂(z.measureLaw φ k : Measure (ι → FiniteMeasure unitInterval))) =
      power (z.testLaw φ k y) q := by
  rw [measureLaw,power,testLaw,empirical_mean hz,empirical_mean hz]
  simp only [eval_measure hφ hP ht]

end

include hφ hd₂ hE hL hT hR hy in
theorem measure_moment (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (q : ℕ) :
    Tendsto (fun u ↦ ∫ x, evalProbe y x ^ q ∂((z u).measureLaw φ (k u) : Measure (ι → FiniteMeasure unitInterval))) f
      (𝓝 (recordMoment (shapes (diffusion φ (slopes P)) p) (overlap E p) y q)) := by
  refine (curve_moments hφ hd₂ hE hy hL hT hR hP hH hσ hB q).congr' ?_
  filter_upwards [domain_eventually hL hT hP hH hσ hB,hT.eventually (eventually_gt_atTop 1)]
    with u hu ht
  exact (Row.eval_moment hφ hP ht hu _ _ _).symm

include hφ hd₂ hE hL hT hR hw in
theorem limit_continuous_moments [f.NeBot] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ContinuousMoments Q (shapes (diffusion φ (slopes P)) p) (overlap E p) := by
  intro g hg q
  have he := extend_probe hg
  have hl := measure_moment hφ hd₂ hE he hL hT hR hP hH hσ hB
  have hu := hl (q*2)
  simp_rw [pow_mul] at hu
  have ht : Continuous (evalProbe (extendTest g)) := by
    rw [eval_extend]; exact sample_continuous _
  exact expectation_limit (ht.pow q) (fun x ↦ pow_nonneg (eval_nonneg he x) q)
    hw (Eventually.of_forall fun _ ↦ ⟨empirical_integrable _ _ _,empirical_integrable _ _ _⟩) (hl q) hu

end Blocks

end
end
end PolynomialVisits
