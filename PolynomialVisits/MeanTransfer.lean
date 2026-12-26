module

public import PolynomialVisits.DeltaCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Changing the reference law in the decomposition for both differences -/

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

/-- The comparison law may have non-linear means. -/
structure NearRates (r : ι → ℕ → ℝ≥0) (u : ℕ → ι → ℝ≥0)
    (J : Finset ℕ) (δ E : ℝ) : Prop where
  nonneg : 0 ≤ E
  large : ∀ j ∈ J, 8 ≤ δ*j
  lower : ∀ j ∈ J, ∀ i, δ*j ≤ (u j i:ℝ)
  close : ∀ j ∈ J, ∀ i, |(u j i:ℝ) - r i j| ≤ E

theorem UnitTest.mean (hF : UnitTest μ F) : ‖∫ ω, F ω ∂μ‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const hF.2

theorem UnitTest.variance_bound (hF : UnitTest μ F) : (∫ ω, ‖F ω‖^2 ∂μ) ≤ 1 := by
  simpa using hF.second_cut MeasurableSet.univ

def fluct (μ : Measure Ω) (N : ι → ℕ → Ω → ℕ) (F : Ω → ℂ) (j : ℕ) :=
  extendCounts (centered μ N F j)

def drift (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (u : ℕ → ι → ℝ≥0)
    (U : Ω → ι → ℤ) (F : Ω → ℂ) (j : ℕ) (i : ι) :=
  meanShift μ F U i - (∫ ω, F ω ∂μ) * (displacementRate (fun a ↦ r a j) (u j) i:ℂ)

def firstPart (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (U : Ω → ι → ℤ) (u : ℕ → ι → ℝ≥0) (F : Ω → ℂ) (j : ℕ) (x : ι → ℤ) :=
  fluct μ N F j x + correction (fun a ↦ r a j) (drift μ r u U F j) x

def shiftedError (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (u : ℕ → ι → ℝ≥0)
    (F : Ω → ℂ) (a : ℕ → (ι → ℤ) → ℂ) (j : ℕ) (x : ι → ℤ) :=
  a j x - (∫ ω, F ω ∂μ) * tangentLattice (fun i ↦ r i j) (u j) x

def adjusted (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (U : Ω → ι → ℤ) (u : ℕ → ι → ℝ≥0) (F : Ω → ℂ) (a : ℕ → (ι → ℤ) → ℂ)
    (j : ℕ) (x : ι → ℤ) :=
  firstPart μ r N U u F j x + shiftedError μ r u F a j x

def deviation (μ : Measure Ω) (Z : ℕ → Ω → ι → ℤ) (u : ℕ → ι → ℝ≥0) (F : Ω → ℂ)
    (j : ℕ) (x : ι → ℤ) :=
  weightedLaw μ F (Z j) x - (∫ ω, F ω ∂μ) * qC (u j) x

variable (H : Joint μ r N U Z L M h J δ B C D) (A : Atoms μ r Z J φ W P K)
  (V : NearRates r u J δ E)

include H in
omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem Joint.time (hj : j ∈ J) : 0 < j := H.rates.start.trans (mem_Icc.mp (H.times hj)).1

include H V in
omit [DecidableEq ι] in
theorem Joint.drift_bound (hF : UnitTest μ F) (hj : j ∈ J) (i : ι) :
    ‖drift μ r u U F j i‖ ≤ C + E := by
  refine (norm_sub_le _ _).trans (add_le_add (H.moment.coord H.measU hF i) ?_)
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) hF.mean).trans (V.close j hj i)

include H in
theorem Joint.change (hF : UnitTest μ F) (hj : j ∈ J)
    (he : ∀ x, shiftResidual μ r N Z F U j x = a j x + b j x)
    (u : ℕ → ι → ℝ≥0) (x : ι → ℤ) :
    deviation μ Z u F j x = adjusted μ r N U u F a j x + b j x := by
  let t := fun i ↦ r i j
  have hc : correction t (drift μ r u U F j) x = correction t (meanShift μ F U) x -
      (∫ ω, F ω ∂μ) * correction t (fun i ↦ (displacementRate t (u j) i:ℂ)) x := by
    simp only [correction,drift,sub_mul,Finset.sum_sub_distrib,mul_assoc,mul_sum,t]
  have hr := he x
  unfold shiftResidual atomR at hr
  unfold deviation adjusted firstPart shiftedError fluct tangentLattice
  rw [H.model.centered_cell (H.times hj) hF, hc]
  unfold t
  have hw := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp hr)
  rw [hw]
  ring

include H V in
theorem Joint.shifted_cost (hF : UnitTest μ F) (hj : j ∈ J) (a : ℕ → (ι → ℤ) → ℂ) :
    boxCost r δ j (shiftedError μ r u F a j) ≤ 2 * (boxCost r δ j (a j) +
      inversePrice (Fintype.card ι) E δ * (1 / (j:ℝ)^2)) := by
  have hsmall (i : ι) : δ * j ≤ (r i j:ℝ) := by
    linarith [H.small j (H.times hj) i, V.large j hj]
  unfold boxCost shiftedError
  refine (errorSq_sub (fun x _ ↦ qMass_nonneg _ x) _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  rw [errorSq_scale]
  exact (mul_le_of_le_one_left (qError_nonneg _ _ _)
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) hF.mean 2)).trans
      (tangentLattice_bound H.radius (H.time hj) (V.close j hj) hsmall _)

end
end
end PolynomialVisits
