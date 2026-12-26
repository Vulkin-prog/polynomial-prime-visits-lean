module

public import PolynomialVisits.Fluctuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summable differences for the adjusted good part on the half box -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E P K : ℝ} {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}
  {Y : Type*} [AddCommGroup Y] {φ : (ι → ℤ) →+ Y} {W : ℕ → ℝ}
variable {u : ℕ → ι → ℝ≥0} {i : ι} {x : ι → ℤ}
  {a b : ℕ → (ι → ℤ) → ℂ}

def errorBudget (d h : ℕ) (δ C E : ℝ) :=
  2 * (centralConstant d h δ C + inversePrice d E δ * squareSeries)

def firstBudget (d h : ℕ) (δ C E : ℝ) :=
  2 * (gradientPrice δ h + correctionPrice d (C+E) δ * squareSeries)

def deltaBudget (d h : ℕ) (δ C E : ℝ) :=
  2 * (firstBudget d h δ C E + 6 * errorBudget d h δ C E)

def halfError (r : ι → ℕ → ℝ≥0) (δ : ℝ) (j : ℕ) (f : (ι → ℤ) → ℂ) :=
  errorSq (box (fun i ↦ r i j) (δ*j/2)) (qMass (fun i ↦ r i j)) f

def innerError (r : ι → ℕ → ℝ≥0) (δ : ℝ) (j : ℕ) (f : (ι → ℤ) → ℂ) :=
  errorSq (box (fun i ↦ r i j) (δ*j/2/2)) (qMass (fun i ↦ r i j)) f

variable (H : Joint μ r N U Z L M h J δ B C D) (A : Atoms μ r Z J φ W P K)
  (V : NearRates r u J δ E)

include H V in
theorem Joint.shifted_budget (hF : UnitTest μ F)
    (ha : ∑ j ∈ J, boxCost r δ j (a j) ≤ centralConstant (Fintype.card ι) h δ C) :
    ∑ j ∈ J, boxCost r δ j (shiftedError μ r u F a j) ≤
      errorBudget (Fintype.card ι) h δ C E := by
  refine (sum_le_sum (s := J) (fun j hj ↦ H.shifted_cost V hF hj a)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add ha
    (mul_le_mul_of_nonneg_left (squareSeries_bound J)
      (by unfold inversePrice; positivity))) (by norm_num)

include H V in
theorem Joint.first_gradient (hF : UnitTest μ F) (i : ι) :
    ∑ j ∈ J, boxCost r δ j (delta i (firstPart μ r N U u F j)) ≤
      firstBudget (Fintype.card ι) h δ C E := by
  have hh (j) (hj : j ∈ J) :
      boxCost r δ j (delta i (firstPart μ r N U u F j)) ≤
      2 * (boxCost r δ j (delta i (fluct μ N F j)) +
        correctionPrice (Fintype.card ι) (C+E) δ * (1 / (j:ℝ)^2)) := by
    have hr : 0 < (j:ℝ) := by exact_mod_cast H.time hj
    have h := delta_correction_cost (H.drift_bound V hF hj) H.radius hr
      (H.small j (H.times hj)) (H.large j hj) i
    have he : delta i (firstPart μ r N U u F j) =
        fun x ↦ delta i (fluct μ N F j) x +
          delta i (correction (fun a ↦ r a j) (drift μ r u U F j)) x := by
      funext x
      unfold delta firstPart
      ring
    rw [he]
    exact (errorSq_add (fun x _ ↦ qMass_nonneg _ x) _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by norm_num))
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  have hδ := H.radius
  exact mul_le_mul_of_nonneg_left (add_le_add (H.fluct_gradient hF i)
    (mul_le_mul_of_nonneg_left (squareSeries_bound J)
      (by unfold correctionPrice pairPrice; positivity))) (by norm_num)

include H V in
theorem Joint.delta_budget (hF : UnitTest μ F)
    (ha : ∑ j ∈ J, boxCost r δ j (a j) ≤ centralConstant (Fintype.card ι) h δ C) (i : ι) :
    ∑ j ∈ J, halfError r δ j (delta i (adjusted μ r N U u F a j)) ≤
      deltaBudget (Fintype.card ι) h δ C E := by
  have hh (j) (hj : j ∈ J) :
      halfError r δ j (delta i (adjusted μ r N U u F a j)) ≤
      2 * (boxCost r δ j (delta i (firstPart μ r N U u F j)) +
        6 * boxCost r δ j (shiftedError μ r u F a j)) := by
    have he : delta i (adjusted μ r N U u F a j) =
        fun x ↦ delta i (firstPart μ r N U u F j) x + delta i (shiftedError μ r u F a j) x := by
      funext x
      unfold delta adjusted
      ring
    rw [he]
    have hs := box_mono (t := fun i ↦ r i j) (show δ*j/2 ≤ δ*j by linarith [H.large j hj])
    have hd := qError_delta i (shiftedError μ r u F a j) (H.positive hj)
      (H.small j (H.times hj)) (H.large j hj)
    exact (errorSq_add (fun x _ ↦ qMass_nonneg _ x) _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (qError_mono hs) hd) (by norm_num))
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (H.first_gradient V hF i)
    (mul_le_mul_of_nonneg_left (H.shifted_budget V hF ha) (by norm_num))) (by norm_num)

end
end
end PolynomialVisits
