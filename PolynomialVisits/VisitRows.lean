module

public import PolynomialVisits.VisitBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The row and Bessel bounds for the projected Poisson process -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M j l h : ℕ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] {φ : (ι → ℤ) →+ (κ → ℤ)}
  {b : ι → ℝ} {D B E K : ℝ} {S : Finset ℕ}
open scoped InnerProductSpace

def visitPrice (φ : (ι → ℤ) →+ (κ → ℤ)) (K B D : ℝ) :=
  rowPrice (Fintype.card κ) (closePrice (Fintype.card κ) K) (farPrice φ K B D)

theorem visitPrice_nonneg (φ : (ι → ℤ) →+ (κ → ℤ)) (hk : 0 ≤ K) (B D : ℝ) :
    0 ≤ visitPrice φ K B D := by
  have hp := projectionSize_pos φ
  unfold visitPrice rowPrice closePrice farPrice visitFactor
  positivity

variable (H : Observations μ r N L M S b B D)
  (q : PoissonBounds φ B (2*D) K)
  {x y : κ → ℤ}

include H q

/-- Equation (rowvis), uniform in the trajectory of target levels. -/
theorem Observations.rowvis (a : ℕ → κ → ℤ) (hj : j ∈ S) :
    ∑ l ∈ S, visitWeight (Fintype.card κ) l * hitCov μ (modelAt φ N) a j l ≤
      visitPrice φ K B D :=
  (H.rows q a).row H.subset hj

/-- Separation of the weight from the process with its exact marginal law.
This estimate also covers larger dimensions, arbitrary subsets of times
and any square-integrable test on the joint probability space. -/
theorem Observations.visit_bessel {F : Ω → ℂ} (hF : MemLp F 2 μ) (a : ℕ → κ → ℤ) :
    ∑ j ∈ S, visitWeight (Fintype.card κ) j *
      ‖(atomScale (Fintype.card κ) j:ℂ) * visitCoeff μ F (modelAt φ N j) (a j)‖^2 ≤
      visitPrice φ K B D * (∫ ω, ‖F ω‖ ^ 2 ∂μ) := by
  let d := Fintype.card κ
  let v := visitBasis μ (modelAt φ N) a
  have hm (j) (hj : j ∈ S) := modelAt_measurable φ (H.meas j hj)
  have he (j) (hj : j ∈ S) : ∑ l ∈ S, visitWeight d l * ‖⟪v j,v l⟫_ℂ‖ ≤ visitPrice φ K B D := by
    refine le_trans (le_of_eq ?_) (H.rowvis q a hj)
    exact sum_congr rfl fun l hl ↦ congrArg _ (visitBasis_inner (hm j hj) (hm l hl) a)
  rw [← norm_sq_toLp hF]
  refine le_trans (le_of_eq ?_) (weighted_bessel (fun _ _ ↦ visitWeight_nonneg _ _)
    (visitPrice_nonneg φ q.positive.le B D) he (hF.toLp F))
  exact sum_congr rfl fun j hj ↦ by rw [← visitBasis_coeff (hm j hj) a hF]

theorem Observations.visit_uniform {F : Ω → ℂ} (hF : UnitTest μ F) (a : ℕ → κ → ℤ) :
    ∑ j ∈ S, visitWeight (Fintype.card κ) j *
      ‖(atomScale (Fintype.card κ) j:ℂ) * visitCoeff μ F (modelAt φ N j) (a j)‖^2 ≤
      visitPrice φ K B D :=
  (H.visit_bessel q hF.sq a).trans
    (mul_le_of_le_one_right (visitPrice_nonneg φ q.positive.le B D) hF.variance_bound)

end
end
end PolynomialVisits
