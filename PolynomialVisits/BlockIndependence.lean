module

public import PolynomialVisits.BlockProducts
public import PolynomialVisits.IndependentPortions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint limit law with independence of groups and of disjoint time increments -/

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

def label (p : ι → ℝ → κ → ℝ) := Set.rangeFactorization (fun a ↦ p a (1/2))

omit [Fintype κ] [DecidableEq κ] [Nonempty I] [DecidableEq ι] [Fintype ι] in
include hE in
theorem distinct_overlap (p : ι → ℝ → κ → ℝ) (a b : ι) (hne : label p a ≠ label p b) :
    overlap E p a b = 0 := by
  have hh : p b (1/2) ≠ p a (1/2) := fun he ↦ hne (Subtype.ext he.symm)
  rw [overlap,hE.top_change hh]
  norm_num

include hφ hd₂ hE hL hT hR hw in
theorem has_transform (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    HasTransform Q (shapes (diffusion φ (slopes P)) p) (overlap E p) :=
  fun {_ _} hy ↦ limiting_transform hφ hd₂ hE hy hL hT hR hw hP hH hσ hB

include hφ hd₂ hE hL hT hR in
/-- The measure limit, its Laplace functional, group independence and mixed moments
of Theorem 10.1. The test list can have any finite length, including repetitions. -/
theorem moving_visits (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ Q : ProbabilityMeasure (ι → FiniteMeasure unitInterval),
      Tendsto (fun u ↦ (z u).measureLaw φ (k u)) f (𝓝 Q) ∧
      HasTransform Q (shapes (diffusion φ (slopes P)) p) (overlap E p) ∧
      iIndepFun (groupView (label p)) (Q : Measure (ι → FiniteMeasure unitInterval)) ∧
      ∀ n : ℕ, ∀ {M' : Fin n → ℝ} {Y : Fin n → ι → ℝ → ℝ}, (∀ i, Probe (Y i) (M' i)) →
        Integrable (fun x ↦ ∏ i, evalProbe (Y i) x) Q ∧
        Tendsto (fun u ↦ ∫ x, ∏ i, evalProbe (Y i) x ∂((z u).measureLaw φ (k u) : Measure (ι → FiniteMeasure unitInterval))) f
          (𝓝 (∫ x, ∏ i, evalProbe (Y i) x ∂(Q : Measure (ι → FiniteMeasure unitInterval)))) := by
  obtain ⟨Q,hQ,_⟩ := measure_limit hφ hd₂ hE hL hT hR hP hH hσ hB
  have he : HasTransform Q (shapes (diffusion φ (slopes P)) p) (overlap E p) :=
    has_transform hφ hd₂ hE hL hT hR hQ hP hH hσ hB
  have hc := shapes_bound (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2) p
  refine ⟨Q,hQ,he,?_,fun _ {_ _} hy ↦ joint_moments hφ hd₂ hE hL hT hR hQ hy hP hH hσ hB⟩
  exact independent_groups (overlap_form hE p) hc he (label p) (distinct_overlap hE p)

include hφ hd₂ hE hL hT hR hw in
/-- In fact the restrictions of the entire measure vector to the disjoint time windows
are independent, which includes independence of their masses. -/
theorem disjoint_times (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) {R' : Type*} [Fintype R']
    (s t : R' → ℝ) (hs : Pairwise fun i j ↦ Disjoint (Set.Ioc (s i) (t i)) (Set.Ioc (s j) (t j))) :
    iIndepFun (fun i ↦ portion (fun _ ↦ Set.Ioc (s i) (t i))) (Q : Measure (ι → FiniteMeasure unitInterval)) :=
  independent_windows (overlap_form hE p)
    (shapes_bound (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2) p)
    (has_transform hφ hd₂ hE hL hT hR hw hP hH hσ hB) s t hs

end Blocks

end
end
end PolynomialVisits
