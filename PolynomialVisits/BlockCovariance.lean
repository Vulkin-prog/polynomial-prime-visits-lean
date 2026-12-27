module

public import PolynomialVisits.MassCovariance
public import PolynomialVisits.BlockIndependence
public import PolynomialVisits.TimeIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limit correlations and interval masses on a common arithmetic sample -/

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

variable [DecidableEq ι] [f.NeBot]

variable {a₁ a₂ : ι} (he : p a₁ (1/2) = p a₂ (1/2))

omit [DecidableEq ι] in
include hφ hd₂ hE hL hT hR hw in
theorem all_moments (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∀ {y U}, Probe y U → KnownMoments Q (shapes (diffusion φ (slopes P)) p) (overlap E p) y :=
  fun {_ _} hy ↦ limit_moments hφ hd₂ hE hy hL hT hR hw hP hH hσ hB

include hφ hd₂ hE hL hT hR hw in
theorem time_increment (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (a : ι)
    {w s t : ℝ} (hw' : 0 ≤ w) (hs : 0 ≤ s) (ht : s ≤ t) (ht' : t ≤ 1) :
    (∫ μ, exp (-(w * intervalMass a s t μ)) ∂(Q : Measure (ι → FiniteMeasure unitInterval))) =
      ((1+s*w)/(1+t*w)) ^ shapes (diffusion φ (slopes P)) p a :=
  increment_law hw' hs ht ht' (overlap_form hE p) (by simp [overlap])
    (has_transform hφ hd₂ hE hL hT hR hw hP hH hσ hB)

include hφ hd₂ hE hL hT hR hw he in
theorem group_totals (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    covariance (massAt a₁) (massAt a₂) Q =
      shapes (diffusion φ (slopes P)) p a₁ * overlap E p a₁ a₂ ∧
    massCorrelation Q a₁ a₂ = 1 - 2*separation E (p a₂) (p a₁) := by
  have hc := shapes_bound (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2) p
  have hk : ∀ {y U}, Probe y U → KnownMoments Q (shapes (diffusion φ (slopes P)) p) (overlap E p) y :=
    all_moments hφ hd₂ hE hL hT hR hw hP hH hσ hB
  have hc' : shapes (diffusion φ (slopes P)) p a₁ =
      shapes (diffusion φ (slopes P)) p a₂ := by simp only [shapes,he]
  have hs : overlap E p a₁ a₂ = overlap E p a₂ a₁ := by rw [overlap,overlap,separation_swap]
  exact ⟨group_covariance hc (overlap_bound hE p) hk hc' hs,
    group_correlation hc (overlap_bound hE p) hk (by simp [overlap]) (by simp [overlap])
      hc' (Occupation.rho_pos ..) hs⟩

include hφ hd₂ hE hL hT hR hw in
theorem same_totals (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    (he : ∀ b ∈ E, p a₁ b = p a₂ b) :
    massAt a₁ =ᵐ[(Q : Measure (ι → FiniteMeasure unitInterval))] massAt a₂ := by
  have hc := shapes_bound (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2) p
  have hh : separation E (p a₁) (p a₂) = 0 := by
    rcases separation_cases E (p a₁) (p a₂) with hh'|⟨hx,hn⟩
    · exact hh'
    · exact (hn (he _ hx)).elim
  exact equal_totals hc (overlap_bound hE p)
    (all_moments hφ hd₂ hE hL hT hR hw hP hH hσ hB)
    (by simp [overlap]) (by simp [overlap]) (by simp only [shapes,he _ hE.half])
    (by rw [overlap,separation_swap,hh];simp) (by simp [overlap,hh])

end Blocks

end
end
end PolynomialVisits
