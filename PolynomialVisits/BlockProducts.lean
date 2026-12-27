module

public import PolynomialVisits.BlockReadings
public import PolynomialVisits.ProbeProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint convergence in all moments of integrals against the occupation measures -/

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

variable {R' : Type*} [Fintype R'] [DecidableEq R'] {M' : R' → ℝ} {Y : R' → ι → ℝ → ℝ}
    (hY : ∀ i, Probe (Y i) (M' i))

include hφ hd₂ hE hL hT hR hw hy in
theorem limit_moments [f.NeBot] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    KnownMoments Q (shapes (diffusion φ (slopes P)) p) (overlap E p) y :=
  ContinuousMoments.extend hy (shapes_bound (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2) p)
    (limit_continuous_moments hφ hd₂ hE hL hT hR hw hP hH hσ hB)

include hφ hd₂ hE hL hT hR hw hY in
/-- The last assertion of Theorem 10.1. The finite list can repeat a test arbitrarily
many times, giving every joint moment, with arbitrary endpoint values. -/
theorem joint_moments [f.NeBot] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Integrable (fun x ↦ ∏ i, evalProbe (Y i) x) Q ∧
    Tendsto (fun u ↦ ∫ x, ∏ i, evalProbe (Y i) x ∂((z u).measureLaw φ (k u) : Measure (ι → FiniteMeasure unitInterval))) f
      (𝓝 (∫ x, ∏ i, evalProbe (Y i) x ∂(Q : Measure (ι → FiniteMeasure unitInterval)))) := by
  have he (s : Finset R') := limit_moments hφ hd₂ hE (probe_sum hY s) hL hT hR hw
    hP hH hσ hB (Fintype.card R')
  have hk := product_mean (Q := Q) hY (fun s ↦ (he s).1)
  refine ⟨hk.1,?_⟩
  rw [hk.2]
  have hi (u : α') := product_mean (Q := (z u).measureLaw φ (k u)) hY
    (fun s ↦ empirical_integrable _ _ _)
  simp_rw [fun u ↦ (hi u).2,productFormula]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun s _ ↦ Tendsto.const_mul _ ?_)
  rw [(he sᶜ).2]
  exact measure_moment hφ hd₂ hE (probe_sum hY sᶜ) hL hT hR hP hH hσ hB _

include hφ hd₂ hE hL hT hR hw hy in
theorem limiting_transform [DecidableEq ι] [f.NeBot] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    functional Q (evalProbe y) = transform (shapes (diffusion φ (slopes P)) p) (overlap E p) y :=
  KnownMoments.functional_eq hy
    (shapes_bound (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2) p)
    (overlap_form hE p) (overlap_bound hE p)
    (limit_moments hφ hd₂ hE hy hL hT hR hw hP hH hσ hB)

end Blocks

end
end
end PolynomialVisits
