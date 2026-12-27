module

public import PolynomialVisits.UniformTilt
public import PolynomialVisits.TwoMeans
public import PolynomialVisits.DiscrepancyMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moments under the product matching, including the total discrepancy -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable {R δ x₀ D₀ ρ w q u₀ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ}
  {r : ∀ i, PolynomialVisits.Row (J i)}
  {l : ∀ i, Fin (r i).d → J i → ℤ}
  {p₀ : ℕ}

variable (hI : Inside L t (joinBlocks m) θ R δ)
  (ht : threshold J c σ B R δ ≤ t) (ht' : t ≤ M)
  (hx : 0 ≤ x₀) (hx' : x₀ ≤ t^2)
  (hY : Inside L t (joinBlocks m) (angle φ y) R δ)

theorem product_mean {X : I → Type*} {μ f : ∀ i, X i → ℝ} {K : I → ℝ}
    (hw : ∀ i, Weight (μ i)) (hp : ∀ i z, 0 ≤ f i z) (hu : ∀ i, Moment (μ i) (f i) (K i)) :
    Moment (massProduct μ) (fun z ↦ ∏ i, f i (z i)) (∏ i, K i) := by
  let g (i : I) := ∑' z, μ i z * f i z
  have hn : ∀ i z, 0 ≤ μ i z * f i z := fun i z ↦ mul_nonneg ((hw i).pos z) (hp i z)
  have he : HasSum (fun z : ∀ i, X i ↦ massProduct μ z * ∏ i, f i (z i)) (∏ i, g i) := by
    simp only [massProduct,←prod_mul_distrib]
    exact dependent_mass (f := fun i z ↦ μ i z * f i z) hn (fun i ↦ (hu i).1.hasSum)
  exact ⟨he.summable,he.tsum_eq.le.trans (Finset.prod_le_prod₀
    (fun i _ ↦ tsum_nonneg (hn i)) (fun i _ ↦ (hu i).2))⟩

def rowSpeed (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B : ℝ) (i : I) :=
  distanceRate (J i) (c.roots i) σ B / 2

def totalFee (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B : ℝ) :=
  ∏ i, exponentialCost (distanceRate (J i) (c.roots i) σ B) (distanceFactor (c.roots i) σ B)

theorem discrepancy_nonnegative (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (z : Plans J L M B) : 0 ≤ totalD P s L M B z :=
  sum_nonneg fun i _ ↦ by unfold errorsAt discrepancy; exact distance_nonneg _ _

include D in
omit [Fintype I] in
theorem Prepared.speed (i : I) : 0 < rowSpeed J c σ B i :=
  half_pos (distanceRate_bounds (J i) D.sigma (D.data i).sample.scale.roots.pos D.base).1

include D in
theorem Prepared.total_moment [Nonempty I] :
    Moment G.coupled (fun z ↦ exp (commonRate (rowSpeed J c σ B) * totalD P s L M B z))
      (totalFee J c σ B) := by
  let f (i : I) (z : Pair J L M B i) := exp (rowSpeed J c σ B i * errorsAt P s L M B i z)
  have h : Moment G.coupled (fun z ↦ ∏ i, f i (z i)) (totalFee J c σ B) :=
    product_mean (f := f) (fun i ↦ (G.plans i).weight) (fun _ _ ↦ (exp_pos _).le)
      (fun i ↦ (D.data i).sample.exponential_moment (G.plans i) (D.samples i).bounded
        D.base (by linarith [(D.data i).size]) (D.samples i).cutoff)
  rw [←one_mul (totalFee J c σ B)]
  refine h.dominate G.coupled_weight (fun _ ↦ (exp_pos _).le) one_pos fun z ↦ ?_
  rw [one_mul,totalD,mul_sum,exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) (fun i _ ↦
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (common_le _ D.speed i) (by unfold errorsAt discrepancy; exact distance_nonneg _ _)))

end Blocks

end
end
end PolynomialVisits
