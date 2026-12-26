module

public import PolynomialVisits.MeanTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise and difference bounds for the fluctuation and degree-one terms -/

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

theorem UnitTest.cell_bound {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (hF : UnitTest μ F) {Y : Ω → X} (hY : Measurable Y) (x : X) :
    ‖weightedLaw μ F Y x‖ ≤ μ.real {ω | Y ω = x} :=
  hF.mass_cut (measurableSet_eq_fun hY measurable_const)

omit [IsProbabilityMeasure μ] in
theorem one_cell {X : Type*} [MeasurableSpace X] [MeasurableEq X] {Y : Ω → X}
    (hY : Measurable Y) (x : X) :
    weightedLaw μ (fun _ ↦ 1) Y x = (μ.real {ω | Y ω = x} : ℂ) := by
  have hm : MeasurableSet {ω | Y ω = x} := measurableSet_eq_fun hY measurable_const
  rw [weightedLaw,integral_indicator hm,setIntegral_const,Complex.real_smul,mul_one]

theorem delta_qC_bound {t : ι → ℝ≥0} {R : ℝ} (ht : ∀ i, 0 < (t i:ℝ))
    (hs : ∀ i, 4*R ≤ (t i:ℝ)) (hx : x ∈ box t R) (i : ι) :
    ‖delta i (qC t) x‖ ≤ qMass t x := by
  have he := neighbor_ratio (ht i) (fun a ↦ (box_pos ht hs hx a).le)
  have he' : delta i (qC t) x = ↑(qMass t x * slope t i x) := by
    change (↑(qMass t (x-stepAt i)) : ℂ) - ↑(qMass t x) = _
    rw [he,slope,mul_sub,mul_one,Complex.ofReal_sub]
  rw [he', Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (qMass_nonneg _ _)]
  exact mul_le_of_le_one_right (qMass_nonneg _ _) (slope_bound (ht i) (hs i) hx)

def mainFactor (d : ℕ) (C E : ℝ) := 2 + d * (C + E)

variable (H : Joint μ r N U Z L M h J δ B C D) (A : Atoms μ r Z J φ W P K)
  (V : NearRates r u J δ E)

include H in
omit [DecidableEq ι] in
theorem Joint.q_law (hj : j ∈ J) (x : ι → ℤ) : qMass (fun i ↦ r i j) x =
    μ.real {ω | liftN N j ω = x} := by
  have he := congrFun (H.model.poisson_law (H.times hj)) x
  rw [qC, one_cell (liftN_measurable (H.measN j hj)), Complex.ofReal_inj] at he
  exact he

include H in
omit [DecidableEq ι] in
theorem Joint.fluct_bound (hF : UnitTest μ F) (hj : j ∈ J) (x : ι → ℤ) :
    ‖fluct μ N F j x‖ ≤ 2 * qMass (fun i ↦ r i j) x := by
  rw [fluct,H.model.centered_cell (H.times hj) hF,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [H.q_law hj]
    exact hF.cell_bound (liftN_measurable (H.measN j hj)) _
  rw [norm_mul,qC_norm]
  exact mul_le_of_le_one_left (qMass_nonneg _ _) hF.mean

include H V in
theorem Joint.first_bound (hF : UnitTest μ F) (hj : j ∈ J)
    (hx : x ∈ box (fun i ↦ r i j) (δ*j)) :
    ‖firstPart μ r N U u F j x‖ ≤
      mainFactor (Fintype.card ι) C E * qMass (fun i ↦ r i j) x := by
  unfold firstPart mainFactor
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add (H.fluct_bound hF hj x) ?_)
  unfold correction
  refine (norm_sum_le _ _).trans ?_
  have h (i : ι) (_ : i ∈ (univ : Finset ι)) :
      ‖drift μ r u U F j i * delta i (qC (fun i ↦ r i j)) x‖ ≤
        (C+E) * qMass (fun i ↦ r i j) x := by
    rw [norm_mul]
    exact mul_le_mul (H.drift_bound V hF hj i)
      (delta_qC_bound (H.positive hj) (H.small j (H.times hj)) hx i) (norm_nonneg _)
      (add_nonneg H.nonneg V.nonneg)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using sum_le_sum h

def gradientPrice (δ : ℝ) (h : ℕ) := 8 * ((8 * (1 / (4 * δ)) + 24) * (8 * h))

include H in
theorem Joint.fluct_gradient (hF : UnitTest μ F) (i : ι) :
    ∑ j ∈ J, boxCost r δ j (delta i (fluct μ N F j)) ≤ gradientPrice δ h := by
  have hv := H.model.first_differences H.rates hF.sq H.radius H.small (stepAt i)
  rw [step_length, pow_one] at hv
  have hJ : J ⊆ (Icc L M).filter (fun j : ℕ ↦ (1:ℝ) ≤ δ * j) := by
    intro j hj
    exact mem_filter.mpr ⟨H.times hj, by linarith [H.large j hj]⟩
  have h1 := sum_le_sum_of_subset_of_nonneg
    (f := fun j ↦ boxCost r δ j (delta i (fluct μ N F j))) hJ
    (fun _ _ _ ↦ boxCost_nonneg _ _ _ _)
  simp only [Nat.cast_one] at hv
  refine h1.trans (hv.trans ?_)
  have hd := H.radius
  unfold gradientPrice
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) hF.variance_bound) (by positivity)) (by norm_num)

end
end
end PolynomialVisits
