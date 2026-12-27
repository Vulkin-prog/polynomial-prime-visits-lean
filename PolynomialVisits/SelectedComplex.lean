module

public import PolynomialVisits.SelectedDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted comparison for arbitrary complex tests -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

def Close (T : ℝ) (n : ℕ) (f g : ℕ → ℂ) (C : ℝ) :=
  ∑ i ∈ range n, √(T+i)*‖f i-g i‖ ≤ C*n*rate n

theorem Close.symm {f g : ℕ → ℂ} (h : Close T n f g C) : Close T n g f C := by
  unfold Close
  simp_rw [norm_sub_rev (g _) (f _)]
  exact h

theorem Close.add {f g h : ℕ → ℂ} (h₁ : Close T n f g C) (h₂ : Close T n g h A) :
    Close T n f h (C+A) := by
  unfold Close at *
  rw [add_mul,add_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ ↦ by
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ (g i) _) (sqrt_nonneg _)

variable {W : Ω → ℤ} {F : Ω → ℂ} (hf : ∀ z, ‖F z‖ ≤ 1)
include hf

omit [IsProbabilityMeasure μ] in
theorem unit_test : UnitTest μ F :=
  ⟨Measurable.of_discrete.aestronglyMeasurable,Eventually.of_forall hf⟩

theorem split_line (U : Ω → ℤ) (x : ℤ) :
    (weightedLaw μ F U x).re = realAt μ (fun z ↦ (F z).re) U x ∧
    (weightedLaw μ F U x).im = realAt μ (fun z ↦ (F z).im) U x := by
  have hh := (unit_test (μ := μ) hf).int.indicator (Set.to_countable {z | U z = x}).measurableSet
  constructor
  · refine (integral_re hh).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases h : U z = x <;> simp [h]
  refine (integral_im hh).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases h : U z = x <;> simp [h]

variable {P : ℝ} (D : Regular μ X T m C n) (hp : 1 ≤ P)
  (hw : ∀ z, |(W z:ℝ)| ≤ 2^depth P n)

include D hp hw in
theorem Regular.complex_select (hk : Follows k n m A) (ha : 0 ≤ A) :
    Close T n (line μ F (displaced X W) k) (line μ F X k) (2*selectionPrice C A P) := by
  have hr := D.real_select (fun z ↦ (Complex.abs_re_le_norm (F z)).trans (hf z)) hp hw hk ha
  have hi := D.real_select (fun z ↦ (Complex.abs_im_le_norm (F z)).trans (hf z)) hp hw hk ha
  unfold Close
  refine le_trans ?_ ((add_le_add hr hi).trans_eq (by ring))
  rw [←sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (sqrt_nonneg _)
  simp only [line,Complex.sub_re,Complex.sub_im,(split_line hf _ _).1,(split_line hf _ _).2,change]
  exact le_rfl

end Short

end
end
end PolynomialVisits
