module

public import PolynomialVisits.LevelTransfer
public import PolynomialVisits.VisitDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The visit transfer estimate for arbitrary deterministic coefficients -/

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

def visit {X : Type*} (Z : Ω → X) (k : X) (ω : Ω) : ℂ := if Z ω = k then 1 else 0

def visitDiff (Z : ℕ → Ω → ι → ℤ) (N : ι → ℕ → Ω → ℕ)
    (φ : (ι → ℤ) →+ (κ → ℤ)) (a : ℕ → κ → ℤ) (j : ℕ) (ω : Ω) :=
  visit (φ ∘ Z j) (a j) ω - visit (φ ∘ liftN N j) (a j) ω

omit [MeasurableSpace Ω] in
theorem visit_indicator {X : Type*} (Z : Ω → X) (k : X) :
    visit Z k = {ω | Z ω = k}.indicator (fun _ ↦ 1) := by
  funext ω
  simp [visit,Set.indicator]

theorem visit_measurable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {Z : Ω → X}
    (hZ : Measurable Z) (k : X) : Measurable (visit Z k) := by
  rw [visit_indicator]
  exact measurable_const.indicator (measurableSet_eq_fun hZ measurable_const)

theorem visit_integrable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {Z : Ω → X}
    (hZ : Measurable Z) (k : X) : Integrable (visit Z k) μ := by
  rw [visit_indicator]
  exact (integrable_const _).indicator (measurableSet_eq_fun hZ measurable_const)

theorem visit_mean {X : Type*} (μ : Measure Ω) (F : Ω → ℂ) (Z : Ω → X) (k : X) :
    (∫ ω, F ω * visit Z k ω ∂μ) = weightedLaw μ F Z k := by
  unfold weightedLaw
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h : Z ω = k <;> simp [visit,Set.indicator,h]

omit [DecidableEq ι] in
theorem visit_difference (hF : UnitTest μ F) (hx : Measurable (Z j))
    (hy : ∀ i, Measurable (N i j)) (φ : (ι → ℤ) →+ (κ → ℤ)) (a : ℕ → κ → ℤ) :
    (∫ ω, F ω * visitDiff Z N φ a j ω ∂μ) = coupledGap μ Z N F φ j (a j) := by
  have hφ : Measurable φ := Measurable.of_discrete
  simp only [visitDiff,mul_sub]
  rw [integral_sub ((visit_integrable (hφ.comp hx) _).bdd_mul hF.1 hF.2)
    ((visit_integrable (hφ.comp (liftN_measurable hy)) _).bdd_mul hF.1 hF.2),
    visit_mean,visit_mean]
  rfl

/-- Equation (visittransfer) in every positive dimension. -/
theorem Joint.visit_transfer (H : Joint μ r N U Z L M h J δ B C D)
    (A₀ : Atoms μ r Z J φ (atomScale (Fintype.card κ)) P K)
    (hd : 0 < Fintype.card κ) (q : PoissonBounds φ B₀ E K)
    (hr : ∀ j ∈ J, LinearRange b (fun i ↦ r i j) j B₀ E)
    (hJ : J ⊆ S) (hs : ∀ j ∈ S, 0 < j) (hx : ∀ j ∈ S, Measurable (Z j))
    (hy : ∀ j ∈ S, ∀ i, Measurable (N i j))
    (hu : ∀ j ∈ S \ J, ∀ k, atomScale (Fintype.card κ) j * μ.real {ω | φ (Z j ω) = k} ≤ P)
    (hv : ∀ j ∈ S \ J, ∀ k, atomScale (Fintype.card κ) j * μ.real {ω | φ (liftN N j ω) = k} ≤ K)
    (he : ∑ j ∈ S \ J, 1 / atomScale (Fintype.card κ) j ≤ R)
    (a : ℕ → κ → ℤ) (d : ℕ → ℂ) :
    (∫ ω, ‖∑ j ∈ S, d j * visitDiff Z N φ a j ω‖ ∂μ) ≤
      √(∑ j ∈ S, ‖d j‖^2 / atomScale (Fintype.card κ) j) *
        √((P+K)^2 * R + localPrice φ h δ B C D P K) := by
  have hφ : Measurable φ := Measurable.of_discrete
  refine visit_duality (fun j hj ↦ scale_pos_time (hs j hj)) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun F hF ↦ ?_) d
  · exact (visit_measurable (hφ.comp (hx j hj)) _).sub
      (visit_measurable (hφ.comp (liftN_measurable (hy j hj))) _)
  · exact (visit_integrable (hφ.comp (hx j hj)) _).sub
      (visit_integrable (hφ.comp (liftN_measurable (hy j hj))) _)
  refine le_trans (le_of_eq ?_) (H.transfer A₀ hd q hr hF hJ hs hx hy hu hv he a)
  exact sum_congr rfl fun j hj ↦ by rw [visit_difference hF (hx j hj) (hy j hj)]

end
end
end PolynomialVisits
