module

public import PolynomialVisits.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The estimate (weightl2) for the coupled weighted remainder -/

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

/-- Probabilistic assumptions used for large indices. The set of indices
on which the common shift works can be a proper subset of the time interval. -/
structure Joint (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ) (U : Ω → ι → ℤ)
    (Z : ℕ → Ω → ι → ℤ) (L M h : ℕ) (J : Finset ℕ) (δ B C D : ℝ) : Prop where
  model : Counts μ r N L M
  rates : Rates (fun a j ↦ (r a j : ℝ)) L M h
  times : J ⊆ Icc L M
  radius : 0 < δ
  small : ∀ j ∈ Icc L M, ∀ b, 4 * (δ * j) ≤ (r b j : ℝ)
  large : ∀ j ∈ J, 2 ≤ δ * j
  pos : 0 < B
  upper : ∀ j ∈ J, ∀ a, (r a j:ℝ) ≤ B * j
  measN : ∀ j ∈ J, ∀ a, Measurable (N a j)
  measZ : ∀ j ∈ J, Measurable (Z j)
  nonneg : 0 ≤ C
  moment : ShiftMoment μ U C
  measU : Measurable U
  matched : ∑ j ∈ J, √(mismatch μ N U Z j) ≤ D

/-- Only the maximum-atom bounds from (pcmax) and (actualtail) are needed
here. The scale `W j` need not be a power of `j`. -/
structure Atoms (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (Z : ℕ → Ω → ι → ℤ) (J : Finset ℕ)
    (φ : (ι → ℤ) →+ Y) (W : ℕ → ℝ) (P K : ℝ) : Prop where
  pw : ∀ j ∈ J, 0 ≤ W j
  pa : 0 ≤ P
  pq : 0 ≤ K
  actual : ∀ j ∈ J, ∀ y, W j * μ.real {ω | φ (Z j ω) = y} ≤ P
  poisson : ∀ j ∈ J, ∀ y, W j * pushMass φ (qMass (fun i ↦ r i j)) y ≤ K

def shiftResidual (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (Z : ℕ → Ω → ι → ℤ) (F : Ω → ℂ) (U : Ω → ι → ℤ) (j : ℕ) :=
  atomR (fun a ↦ r a j) (Z j) (liftN N j) μ F U

def peakBound (d : ℕ) (P K C : ℝ) := P + K + d * (C * (K + K))

def weightedBound (d h : ℕ) (δ B C D P K : ℝ) :=
  projectionConstant K (peakBound d P K C) (centralConstant d h δ C) (tailConstant d C δ B D)

variable (H : Joint μ r N U Z L M h J δ B C D) (A : Atoms μ r Z J φ W P K)

include H in
omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem Joint.positive (hj : j ∈ J) (i : ι) : 0 < (r i j:ℝ) :=
  H.rates.pos i j (H.times hj)

include H A in
theorem Joint.peak_shiftResidual (hF : UnitTest μ F) (hj : j ∈ J) :
    Peak φ (W j) (shiftResidual μ r N Z F U j) (peakBound (Fintype.card ι) P K C) := by
  have hw := A.pw j hj
  have hz := hF.peak hw (H.measZ j hj) (A.actual j hj)
  have hn := hF.peak_poisson hw (liftN_measurable (H.measN j hj))
    (H.model.poisson_law (H.times hj)) (A.poisson j hj)
  have hc := Peak.correction hw A.pq (H.moment.coord H.measU hF) (A.poisson j hj)
  exact (hz.sub hw hn).sub hw hc

include H A in
/-- Equation (weightl2), uniformly over complex tests. Surjectivity,
rank and the dimension of the image are immaterial after (pcmax). -/
theorem Joint.weighted_projection (hF : UnitTest μ F) :
    ∑ j ∈ J, lawCost (W j) (pushMass φ (shiftResidual μ r N Z F U j)) ≤
      weightedBound (Fintype.card ι) h δ B C D P K := by
  obtain ⟨a,b,he,ha,hc,hb,hd⟩ := H.model.decomposition H.rates H.times H.radius H.small
    H.large H.pos H.upper H.measN H.measZ H.nonneg H.moment H.measU hF H.matched
  have hp := A.pa
  have hq := A.pq
  have hu := H.nonneg
  exact projected_cost (φ := fun _ ↦ φ) (p := fun j ↦ qMass (fun i ↦ r i j))
    (T := fun j ↦ box (fun i ↦ r i j) (δ * j)) (a := a) (b := b)
    (f := shiftResidual μ r N Z F U) A.pw A.pq
    (show 0 ≤ peakBound (Fintype.card ι) P K C by unfold peakBound; positivity)
    (fun _ _ ↦ qMass_nonneg _) (fun _ _ ↦ qMass_sum _)
    (fun j hj ↦ qMass_box (H.positive hj) (H.small j (H.times hj)))
    (fun j _ ↦ he j) (fun j _ ↦ ha j) hb A.poisson
    (fun _ hj ↦ (H.peak_shiftResidual A hF hj).2) hc hd

end
end
end PolynomialVisits
