module

public import PolynomialVisits.FourierMethod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Empirical laws on a finite sample with multiplicities -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped ENNReal Topology
variable {S E : Type*} [MeasurableSpace E] [Zero E]
    {s : Finset S} {X : S → E}

/-- Push forward a finite uniform sample. The convention for an empty sample
is irrelevant as soon as the arithmetic coupling exists. -/
def empirical (s : Finset S) (X : S → E) : ProbabilityMeasure E :=
  ⟨if s.Nonempty then (s.card:ℝ≥0∞)⁻¹ • ∑ z ∈ s, Measure.dirac (X z)
    else Measure.dirac 0,by
    split
    next h =>
      constructor
      have hp : (s.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
      rw [_root_.smul_apply,_root_.sum_apply]
      simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),sum_const,nsmul_eq_mul,
        mul_one,smul_eq_mul]
      exact ENNReal.inv_mul_cancel hp (by finiteness)
    next => infer_instance⟩

theorem empirical_eq (hs : s.Nonempty) (X : S → E) :
    (empirical s X : Measure E) =
      (s.card:ℝ≥0∞)⁻¹ • ∑ z ∈ s, Measure.dirac (X z) := by
  exact ite_eq_left hs

theorem empirical_empty (hs : ¬s.Nonempty) (X : S → E) :
    (empirical s X : Measure E) = Measure.dirac 0 := by
  exact ite_eq_right hs

variable [MeasurableSingletonClass E]

theorem empirical_integrable (s : Finset S) (X : S → E) (f : E → ℝ) :
    Integrable f (empirical s X) := by
  by_cases hs : s.Nonempty
  · rw [empirical_eq hs]
    exact (integrable_finsetSum_measure.mpr (fun _ _ ↦ integrable_dirac (by finiteness))).smul_measure
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast (card_pos.mpr hs).ne'))
  rw [empirical_empty hs]
  exact integrable_dirac (by finiteness)

theorem empirical_mean (hs : s.Nonempty) (X : S → E) (f : E → ℝ) :
    (∫ x, f x ∂(empirical s X)) = (∑ z ∈ s, f (X z)) / s.card := by
  rw [empirical_eq hs,integral_smul_measure,integral_finsetSum_measure (f := f) (μ := fun z ↦ Measure.dirac (X z))
    (fun _ _ ↦ integrable_dirac (by finiteness))]
  simp [ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]

theorem empirical_ae (hs : s.Nonempty) {p : E → Prop} (hp : ∀ z ∈ s, p (X z)) :
    ∀ᵐ x ∂(empirical s X : Measure E), p x := by
  rw [empirical_eq hs,ae_iff,_root_.smul_apply]
  have h : ∀ᵐ x ∂(∑ z ∈ s, Measure.dirac (X z)), p x := by
    rw [ae_finsetSum_measure_iff]
    intro z hz
    rw [ae_dirac_eq]
    exact hp z hz
  rw [ae_iff.mp h,smul_zero]

theorem empirical_finite (s : Finset S) (Y : S → ℝ) : FinitePowers (empirical s Y) :=
  fun _ ↦ empirical_integrable _ _ _

theorem empirical_nonneg (s : Finset S) {Y : S → ℝ} (h : ∀ z, 0 ≤ Y z) :
    Positive (empirical s Y) := by
  by_cases hs : s.Nonempty
  · exact empirical_ae hs fun z _ ↦ h z
  rw [Positive,empirical_empty hs]
  rw [ae_dirac_eq]
  exact (le_refl (0:ℝ))

end Occupation

end
end
end PolynomialVisits
