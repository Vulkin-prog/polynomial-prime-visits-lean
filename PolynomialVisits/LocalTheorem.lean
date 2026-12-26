module

public import PolynomialVisits.ScaledTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both upper bounds in Theorem 1.2 with the suprema taken inside the sums -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {κ : Type*} [Fintype κ] {φ : (ι → ℤ) →+ (κ → ℤ)}
  {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ} {m : ℕ → ι → ℝ≥0}
  {b : ι → ℝ} {C D B E P K A : ℝ} {k : κ → ℤ}
variable {S : Finset ℕ} {R B₀ : ℝ} {a : ℕ → κ → ℤ}
variable [DecidableEq κ] {lift : κ → ι → ℤ} {L₀ : ℕ}

def localDifference (μ : Measure Ω) (Z : ℕ → Ω → ι → ℤ)
    (b : ι → ℝ) (φ : (ι → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :=
  atomScale (Fintype.card κ) j * μ.real {ω | φ (Z j ω) = k} - normalProfile φ b j k

def localWeighted (μ : Measure Ω) (F : Ω → ℂ) (Z : ℕ → Ω → ι → ℤ)
    (b : ι → ℝ) (φ : (ι → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :=
  (atomScale (Fintype.card κ) j:ℂ) * weightedLaw μ F (φ ∘ Z j) k -
    (normalProfile φ b j k:ℂ) * (∫ ω, F ω ∂μ)

omit [IsProbabilityMeasure μ] in
theorem split_weighted (μ : Measure Ω) (F : Ω → ℂ) (Z : ℕ → Ω → ι → ℤ)
    (N : ι → ℕ → Ω → ℕ) (b : ι → ℝ) (φ : (ι → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :
    localWeighted μ F Z b φ j k = (∫ ω, F ω ∂μ) * gaussianGap μ N b φ j k +
      (transferGap μ Z N F φ j k +
        (atomScale (Fintype.card κ) j:ℂ) * visitCoeff μ F (modelAt φ N j) k) := by
  unfold localWeighted gaussianGap transferGap visitCoeff modelAt coupledGap
  push_cast
  ring

omit [IsProbabilityMeasure μ] in
theorem split_local (hz : Measurable (Z j)) (hn : ∀ i, Measurable (N i j)) (μ : Measure Ω)
    (b : ι → ℝ) (φ : (ι → ℤ) →+ (κ → ℤ)) (k : κ → ℤ) :
    (localDifference μ Z b φ j k:ℂ) = transferGap μ Z N (fun _ ↦ 1) φ j k +
      gaussianGap μ N b φ j k := by
  have hm : Measurable φ := .of_discrete
  rw [localDifference,transferGap,coupledGap,gaussianGap,one_cell (hm.comp hz),
    one_cell (hm.comp (liftN_measurable hn))]
  unfold hitProb modelAt
  simp only [Function.comp_apply]
  push_cast
  ring

variable (H : Joint μ r N U Z L M h J δ B C D)
  (O : Observations μ r N L₀ M S b B₀ E)
  (q : PoissonBounds φ B₀ (2*E) K) (hd : 0 < Fintype.card κ) (hJ : J ⊆ S)
  (hx : ∀ j ∈ S, Measurable (Z j)) (hp : 0 ≤ P)
  (ha : ∀ j ∈ S, ∀ k, atomScale (Fintype.card κ) j * μ.real {ω | φ (Z j ω) = k} ≤ P)
  (he : ∑ j ∈ S \ J, inverseScale (Fintype.card κ) j ≤ R)
include H O q hd hJ hx hp ha he

theorem Joint.unweighted_levels (hl : Lifts φ lift) :
    ∑ j ∈ S, inverseScale (Fintype.card κ) j * (⨆ k, |localDifference μ Z b φ j k|^2) ≤
      2 * (transferPrice φ h δ B C D P K R + (gaussianPrice φ lift B₀ E)^2 * errorSeries) := by
  refine sum_sup_bound (fun _ hj ↦ inverseScale_pos (O.positive_time hj)) fun a ↦ ?_
  have hw := sum_norm_add (inverseScale (Fintype.card κ))
    (fun _ hj ↦ (inverseScale_pos (O.positive_time hj)).le)
    (g := fun j ↦ (localDifference μ Z b φ j (a j):ℂ))
    (fun j hj ↦ split_local (hx j hj) (O.meas j hj) μ b φ (a j))
    (H.scaled_transfer O q hd hJ hx hp ha he (one_test μ) a)
    (O.gaussian_sum hd hl a)
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hw

theorem Joint.weighted_levels (hl : Lifts φ lift) (hF : UnitTest μ F) :
    ∑ j ∈ S, visitWeight (Fintype.card κ) j * (⨆ k, ‖localWeighted μ F Z b φ j k‖^2) ≤
      2 * ((gaussianPrice φ lift B₀ E)^2 * errorSeries +
        2 * (transferPrice φ h δ B C D P K R + visitPrice φ K B₀ E)) := by
  let d := Fintype.card κ
  have hs : ∀ j ∈ S, 0 < j := fun _ hj ↦ O.positive_time hj
  refine sum_sup_bound (fun _ hj ↦ weight_positive (O.positive_time hj)) fun a ↦ ?_
  have ht := H.scaled_transfer O q hd hJ hx hp ha he hF a
  have h₁ := weighted_sum hs (O.gaussian_sum hd hl a) _ hF.mean
  have h₂ : ∑ j ∈ S, visitWeight d j * ‖transferGap μ Z N F φ j (a j)‖^2 ≤
      transferPrice φ h δ B C D P K R := by
    refine le_trans (sum_le_sum fun j hj ↦ ?_) ht
    exact mul_le_mul_of_nonneg_right (weight_smaller (hs j hj)) (sq_nonneg _)
  have hw (j) (_ : j ∈ S) := visitWeight_nonneg d j
  have hv := O.visit_uniform q hF a
  let f (j : ℕ) := transferGap μ Z N F φ j (a j) +
    (atomScale d j:ℂ) * visitCoeff μ F (modelAt φ N j) (a j)
  have h₃ := sum_norm_add (visitWeight d) (g := f) hw (fun _ _ ↦ rfl) h₂ hv
  exact sum_norm_add (visitWeight d) hw (fun j _ ↦ split_weighted μ F Z N b φ j (a j)) h₁ h₃

end
end
end PolynomialVisits
