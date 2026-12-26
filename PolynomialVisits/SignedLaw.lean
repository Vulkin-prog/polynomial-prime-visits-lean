module

public import PolynomialVisits.FirstDifferences
public import PolynomialVisits.SecondOrder
import Mathlib.Tactic.Linarith

/-! # Weighted cell masses and their variation -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}

/-- The weighted law at a single cell, with a complex test variable. -/
def weightedLaw (μ : Measure Ω) (F : Ω → ℂ) (X : Ω → κ) (x : κ) :=
  ∫ ω, {u | X u = x}.indicator F ω ∂μ

def UnitTest (μ : Measure Ω) (F : Ω → ℂ) :=
  AEStronglyMeasurable F μ ∧ ∀ᵐ ω ∂μ, ‖F ω‖ ≤ 1

omit [IsProbabilityMeasure μ] in
theorem UnitTest.cut (hF : UnitTest μ F) {s : Set Ω} (hs : MeasurableSet s) :
    UnitTest μ (s.indicator F) := by
  refine ⟨hF.1.indicator hs, ?_⟩
  filter_upwards [hF.2] with ω hw
  by_cases h : ω ∈ s <;> simp [h, hw]

theorem UnitTest.int (hF : UnitTest μ F) : Integrable F μ := .of_bound hF.1 _ hF.2

theorem UnitTest.sq (hF : UnitTest μ F) : MemLp F 2 μ :=
  (memLp_top_of_bound hF.1 1 hF.2).mono_exponent le_top

theorem UnitTest.second_cut (hF : UnitTest μ F) {s : Set Ω} (hs : MeasurableSet s) :
    (∫ ω, ‖s.indicator F ω‖^2 ∂μ) ≤ μ.real s := by
  rw [← integral_indicator_one hs]
  apply integral_mono_ae (hF.cut hs).sq.norm.integrable_sq ((integrable_const (1:ℝ)).indicator hs)
  filter_upwards [hF.2] with ω hw
  by_cases h : ω ∈ s
  · simpa [h] using pow_le_pow_left₀ (norm_nonneg _) hw 2
  · simp [h]

theorem UnitTest.mass_cut (hF : UnitTest μ F) {s : Set Ω} (hs : MeasurableSet s) :
    ‖∫ ω, s.indicator F ω ∂μ‖ ≤ μ.real s := by
  rw [← integral_indicator_one hs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hF.cut hs).int.norm
    ((integrable_const (1:ℝ)).indicator hs) ?_)
  filter_upwards [hF.2] with ω hw
  by_cases h : ω ∈ s <;> simp [h, hw]

theorem UnitTest.mass_sq (hF : UnitTest μ F) {s : Set Ω} (hs : MeasurableSet s) :
    ‖∫ ω, s.indicator F ω ∂μ‖^2 ≤ μ.real s := by
  have he : μ.real s ≤ 1 := (measureReal_le_one)
  exact (pow_le_pow_left₀ (norm_nonneg _) (hF.mass_cut hs) 2).trans
    (by simpa [_root_.sq] using mul_le_mul_of_nonneg_left he (measureReal_nonneg (μ := μ) (s := s)))

omit [IsProbabilityMeasure μ] in
theorem weightedLaw_cut {X : Ω → κ} (s : Set Ω) (x : κ) :
    weightedLaw μ (s.indicator F) X x =
      ∫ ω, {u | X u = x ∧ u ∈ s}.indicator F ω ∂μ := by
  unfold weightedLaw
  congr 1
  funext ω
  by_cases hx : X ω = x <;> simp [hx, Set.indicator]

/-- Control in total variation, tested first on finite sets to avoid
any summability convention in the statement. -/
def Variation (g : κ → ℂ) (C : ℝ) : Prop :=
  ∀ s : Finset κ, ∑ x ∈ s, ‖g x‖ ≤ C

theorem Variation.summable {g : κ → ℂ} {C : ℝ} (h : Variation g C) : Summable g :=
  (summable_of_sum_le (f := fun x ↦ ‖g x‖) (fun _ ↦ norm_nonneg _) h).of_norm

theorem Variation.bound {g : κ → ℂ} {C : ℝ} (h : Variation g C) :
    ∑' x, ‖g x‖ ≤ C := h.summable.norm.tsum_le_of_sum_le h

theorem Variation.mono {g : κ → ℂ} {C D : ℝ} (h : Variation g C) (hcd : C ≤ D) :
    Variation g D := fun s ↦ (h s).trans hcd

theorem Variation.add {g f : κ → ℂ} {C D : ℝ} (h : Variation g C) (hf : Variation f D) :
    Variation (fun x ↦ g x + f x) (C + D) := by
  intro s
  refine (sum_le_sum (s := s) (fun x _ ↦ norm_add_le (g x) (f x))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (h s) (hf s)

theorem Variation.sub {g f : κ → ℂ} {C D : ℝ} (h : Variation g C) (hf : Variation f D) :
    Variation (fun x ↦ g x - f x) (C + D) := by
  intro s
  refine (sum_le_sum (s := s) (fun x _ ↦ norm_sub_le (g x) (f x))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (h s) (hf s)

theorem Variation.sum {s : Finset ι} {g : ι → κ → ℂ} {C : ι → ℝ}
    (h : ∀ i ∈ s, Variation (g i) (C i)) :
    Variation (fun x ↦ ∑ i ∈ s, g i x) (∑ i ∈ s, C i) := by
  intro T
  refine (sum_le_sum (s := T) (fun x _ ↦ norm_sum_le s (fun i ↦ g i x))).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i hi ↦ h i hi T

theorem Variation.scale {g : κ → ℂ} {C : ℝ} (h : Variation g C) (a : ℂ) :
    Variation (fun x ↦ a * g x) (‖a‖ * C) := by
  intro s
  simp only [norm_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h s) (norm_nonneg _)

theorem Variation.restrict {g : κ → ℂ} {C : ℝ} (h : Variation g C) (s : Set κ) :
    Variation (s.indicator g) C := by
  intro T
  refine (sum_le_sum (g := fun x ↦ ‖g x‖) ?_).trans (h T)
  intro x _
  by_cases hx : x ∈ s <;> simp [hx]

theorem Variation.comp {g : κ → ℂ} {C : ℝ} (h : Variation g C) {u : ι → κ}
    (hu : Function.Injective u) : Variation (fun i ↦ g (u i)) C := by
  intro T
  rw [← sum_image (f := fun x ↦ ‖g x‖) hu.injOn]
  exact h _

omit [IsProbabilityMeasure μ] in
theorem integral_variation {g : κ → Ω → ℂ} {H : Ω → ℝ}
    (hg : ∀ x, Integrable (g x) μ) (hi : Integrable H μ)
    (hu : ∀ T : Finset κ, ∀ᵐ ω ∂μ, ∑ x ∈ T, ‖g x ω‖ ≤ H ω) :
    Variation (fun x ↦ ∫ ω, g x ω ∂μ) (∫ ω, H ω ∂μ) := by
  intro T
  refine (sum_le_sum (s := T) (fun x _ ↦ norm_integral_le_integral_norm (g x) (μ := μ))).trans ?_
  have h (x) (_ : x ∈ T) := (hg x).norm
  rw [← integral_finsetSum T h]
  exact integral_mono_ae (integrable_finsetSum T h) hi (hu T)

theorem cell_cost (x : κ) (T : Finset κ) (f : ℂ) :
    ∑ a ∈ T, ‖if x = a then f else 0‖ ≤ ‖f‖ := by
  simp only [apply_ite norm, norm_zero, sum_ite_eq]
  split <;> simp

variable [MeasurableSpace κ] [MeasurableEq κ] {X Y : Ω → κ}

omit [IsProbabilityMeasure μ] in
theorem weightedLaw_variation (hF : Integrable F μ) (hX : Measurable X) :
    Variation (weightedLaw μ F X) (∫ ω, ‖F ω‖ ∂μ) := by
  refine integral_variation
    (g := fun x ↦ {u | X u = x}.indicator F)
    (fun _ ↦ hF.indicator (measurableSet_eq_fun hX measurable_const)) hF.norm ?_
  intro T
  filter_upwards with ω
  simpa only [Set.indicator, Set.mem_ofPred] using cell_cost (X ω) T (F ω)

theorem weightedLaw_mismatch (hF : UnitTest μ F) (hX : Measurable X) (hY : Measurable Y) :
    Variation (fun x ↦ weightedLaw μ F X x - weightedLaw μ F Y x)
      (2 * μ.real {ω | X ω ≠ Y ω}) := by
  let s := {ω | X ω ≠ Y ω}
  have hs : MeasurableSet s := (measurableSet_eq_fun hX hY).compl
  have hx (x : κ) := hF.int.indicator (measurableSet_eq_fun hX (measurable_const (a := x)))
  have hy (x : κ) := hF.int.indicator (measurableSet_eq_fun hY (measurable_const (a := x)))
  have h : (∫ ω, s.indicator (fun _ ↦ (2:ℝ)) ω ∂μ) = 2 * μ.real s := by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]
  change Variation _ (2 * μ.real s)
  unfold weightedLaw
  simp_rw [← integral_sub (hx _) (hy _)]
  rw [← h]
  refine integral_variation (g := fun x ↦ {u | X u = x}.indicator F - {u | Y u = x}.indicator F)
    (fun x ↦ (hx x).sub (hy x)) ((integrable_const _).indicator hs) ?_
  intro T
  filter_upwards [hF.2] with ω hw
  by_cases he : X ω = Y ω
  · simp [Set.indicator, s, he]
  · have hh := sum_le_sum (s := T) (fun x _ ↦ norm_sub_le
      (if X ω = x then F ω else 0) (if Y ω = x then F ω else 0))
    rw [sum_add_distrib] at hh
    have hu := hh.trans (add_le_add (cell_cost (X ω) T (F ω)) (cell_cost (Y ω) T (F ω)))
    simpa [Set.indicator, s, he] using hu.trans (show ‖F ω‖ + ‖F ω‖ ≤ 2 by linarith)

end
end
end PolynomialVisits
