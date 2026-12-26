module

public import PolynomialVisits.ProjectLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Point masses of the projected weighted laws and their first corrections -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω → ℂ} {W K P C D : ℝ}

variable [Fintype ι] [AddCommGroup Y] {φ : (ι → ℤ) →+ Y}
  {t : ι → ℝ≥0} {Z : Ω → ι → ℤ} {g g' : (ι → ℤ) → ℂ}

/-- A bound on the atoms of the image at scale `W`. -/
def Peak (φ : (ι → ℤ) →+ Y) (W : ℝ) (g : (ι → ℤ) → ℂ) (C : ℝ) : Prop :=
  Summable g ∧ ∀ y, W * ‖pushMass φ g y‖ ≤ C

omit [Fintype ι] in
theorem Peak.sub (hw : 0 ≤ W) (hg : Peak φ W g C) (hg' : Peak φ W g' D) :
    Peak φ W (fun x ↦ g x - g' x) (C+D) := by
  refine ⟨hg.1.sub hg'.1, fun y ↦ ?_⟩
  rw [pushMass_sub φ hg.1 hg'.1]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans ?_
  rw [mul_add]
  exact add_le_add (hg.2 y) (hg'.2 y)

omit [Fintype ι] in
theorem Peak.scale (hg : Peak φ W g C) (z : ℂ) : Peak φ W (fun x ↦ z * g x) (‖z‖ * C) := by
  refine ⟨hg.1.mul_left _, fun y ↦ ?_⟩
  rw [pushMass_scale, norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hg.2 y) (norm_nonneg _)

omit [Fintype ι] in
theorem Peak.sum {I : Type*} {s : Finset I} {g : I → (ι → ℤ) → ℂ} {c : I → ℝ}
    (hw : 0 ≤ W) (hg : ∀ i ∈ s, Peak φ W (g i) (c i)) :
    Peak φ W (fun x ↦ ∑ i ∈ s, g i x) (∑ i ∈ s, c i) := by
  have hs (i) (hi : i ∈ s) := (hg i hi).1
  refine ⟨summable_sum hs, fun y ↦ ?_⟩
  rw [pushMass_sum_finset φ hs]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi ↦ (hg i hi).2 y

omit [Fintype ι] in
theorem Peak.translate (hg : Peak φ W g C) (v) : Peak φ W (fun x ↦ g (x - v)) C := by
  refine ⟨hg.1.comp_injective (i := fun x ↦ x-v) (fun _ _ h ↦ sub_left_inj.mp h),
    fun y ↦ ?_⟩
  rw [pushMass_translate]
  exact hg.2 _

omit [Fintype ι] in
theorem Peak.mono (hg : Peak φ W g C) (h : C ≤ D) : Peak φ W g D :=
  ⟨hg.1,fun y ↦ (hg.2 y).trans h⟩

theorem Peak.q (hk : ∀ y, W * pushMass φ (qMass t) y ≤ K) :
    Peak φ W (qC t) K := by
  refine ⟨qC_sum _,fun y ↦ ?_⟩
  rw [pushMass_qC, Complex.norm_real,Real.norm_of_nonneg (pushMass_nonneg _ (qMass_nonneg _) y)]
  exact hk _

theorem UnitTest.peak (hF : UnitTest μ F) [IsProbabilityMeasure μ]
    (hw : 0 ≤ W) (hZ : Measurable Z)
    (hp : ∀ y, W * μ.real {ω | φ (Z ω) = y} ≤ P) :
    Peak φ W (weightedLaw μ F Z) P := by
  refine ⟨(weightedLaw_variation hF.int hZ).summable, fun y ↦ ?_⟩
  rw [pushMass_law φ hZ hF.int]
  have hm : MeasurableSet {ω | φ (Z ω) = y} :=
    hZ (Set.to_countable {x | φ x = y}).measurableSet
  exact (mul_le_mul_of_nonneg_left (hF.mass_cut hm) hw).trans (hp y)

theorem UnitTest.peak_poisson (hF : UnitTest μ F) [IsProbabilityMeasure μ]
    (hw : 0 ≤ W) (hZ : Measurable Z) (he : qC t = weightedLaw μ (fun _ ↦ 1) Z)
    (hk : ∀ y, W * pushMass φ (qMass t) y ≤ K) :
    Peak φ W (weightedLaw μ F Z) K := by
  refine hF.peak hw hZ (fun y ↦ ?_)
  have h := (Peak.q hk).2 y
  have hm : MeasurableSet {ω | (φ ∘ Z) ω = y} :=
    hZ (Set.to_countable {x | φ x = y}).measurableSet
  rw [he, pushMass_law φ hZ (integrable_const _), weightedLaw, integral_indicator hm,
    setIntegral_const] at h
  simpa only [Function.comp_def, Complex.real_smul, mul_one, Complex.norm_real,
    Real.norm_of_nonneg measureReal_nonneg] using h

variable [DecidableEq ι]

omit [Fintype ι] in
theorem Peak.delta (hw : 0 ≤ W) (hg : Peak φ W g C) (i : ι) :
    Peak φ W (PolynomialVisits.delta i g) (C+C) :=
  Peak.sub hw (hg.translate (Pi.single i 1)) hg

theorem Peak.correction {v : ι → ℂ} (hw : 0 ≤ W) (hK : 0 ≤ K) (hv : ∀ i, ‖v i‖ ≤ C)
    (hk : ∀ y, W * pushMass φ (qMass t) y ≤ K) :
    Peak φ W (PolynomialVisits.correction t v) (Fintype.card ι * (C * (K+K))) := by
  have h (i) (_ : i ∈ (univ : Finset ι)) :=
    (((Peak.q hk).delta hw i).scale (v i)).mono
      (mul_le_mul_of_nonneg_right (hv i) (add_nonneg hK hK))
  unfold PolynomialVisits.correction
  simpa only [sum_const,card_univ,nsmul_eq_mul] using Peak.sum hw h

end
end
end PolynomialVisits
