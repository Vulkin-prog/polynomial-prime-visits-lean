module

public import PolynomialVisits.BlockTotals
public import PolynomialVisits.ResolventLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint Laplace formula on the original integer rows -/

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

variable [DecidableEq ι]

include hφ hd₂ hE hy hL hT hR in
theorem curve_laplace (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun u ↦ Occupation.laplace ((z u).testLaw φ (k u) y) (-1)) f
      (𝓝 (transform (shapes (diffusion φ (slopes P)) p) (overlap E p) y)) :=
  transform_limit (shapes_bound (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2) p) hy
    (overlap_form hE p) (overlap_bound hE p)
    (curve_array hφ hd₂ hE hy hL hT hR hP hH hσ hB)

include hφ hd₂ hE hy hL hT hR in
/-- Formula (laplace) for the actual joint counts, with all groups in one matrix.
The integral in each component is a sum over visits weighted at logarithmic time. -/
theorem curve_transform (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun u ↦ (∑ x ∈ (z u).domain, exp (-(z u).tested φ (k u) y x)) /
        (z u).domain.card) f (𝓝 (transform (shapes (diffusion φ (slopes P)) p) (overlap E p) y)) := by
  refine (curve_laplace hφ hd₂ hE hy hL hT hR hP hH hσ hB).congr' ?_
  filter_upwards [domain_eventually hL hT hP hH hσ hB,hT.eventually (eventually_gt_atTop 1)]
    with u hu ht
  rw [Occupation.laplace,Row.testLaw,empirical_mean hu]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [decaying,abs_of_nonneg (Row.test_nonneg hφ hy hP ht (k u) x),neg_one_mul]

end Blocks

end
end
end PolynomialVisits
