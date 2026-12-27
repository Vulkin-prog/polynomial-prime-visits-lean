module

public import PolynomialVisits.CombinedPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From weighted complex discrepancies to a sum of real counts -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {Ω ι κ : Type*} [Fintype ι] {Y Z : ℕ → Ω → κ → ℤ}
    {k : ι → ℕ → κ → ℤ} {w : ι → ℕ → ℝ} {H B : ℝ} {T q d : ℕ}

variable [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ]

omit [Fintype ι] in
theorem weighted_transfer {β : Type*} [Fintype β] {N : β → ℕ → Ω → ℕ}
    {φ : (β → ℤ) →+ (κ → ℤ)} {X : ℕ → Ω → β → ℤ}
    {w : ℕ → ℝ} (k : ℕ → κ → ℤ)
    (hw : ∀ j ∈ Icc 1 T, 0 ≤ w j ∧ w j ≤ H) (hh : 0 ≤ H) (hb : 0 ≤ B)
    (he : ∀ v : ℕ → ℂ, (∫ z, ‖∑ j ∈ Icc 1 T, v j * visitDiff X N φ k j z‖ ∂μ) ≤
      √(∑ j ∈ Icc 1 T, ‖v j‖^2 / atomScale (Fintype.card κ) j) * B) :
    (∫ z, |countAt (fun j ↦ φ ∘ X j) k w T z - countAt (modelAt φ N) k w T z| ∂μ) ≤
      √(visitMass (Fintype.card κ) T) * (H * B) := by
  refine le_trans (le_of_eq ?_) ((he fun j ↦ w j).trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,countAt,countAt,
      Complex.ofReal_sum,Complex.ofReal_sum,← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_mul,Complex.ofReal_mul,point_complex,point_complex,← mul_sub]
    rfl
  · rw [← mul_assoc,← sqrt_sq hh,← sqrt_mul (visitMass_nonneg ..)]
    refine mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) hb
    rw [visitMass_eq,sum_mul]
    refine sum_le_sum fun j hj ↦ ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (hw j hj).1,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hw j hj).1 (hw j hj).2 _) (atomScale_nonneg ..)

variable [IsProbabilityMeasure μ]

theorem combined_transfer (ht : 0 < T)
    (hz : ∀ j ∈ Icc 1 T, Measurable (Z j)) (hy : ∀ j ∈ Icc 1 T, Measurable (Y j))
    (h : ∀ a, (∫ z, |countAt Z (k a) (w a) T z - countAt Y (k a) (w a) T z| ∂μ)
      ≤ √(visitMass d T) * B) :
    (∫ z, |combinedRatio d Z k w T z - combinedRatio d Y k w T z| ∂μ)
      ≤ Fintype.card ι * B / √(visitMass d T) := by
  have hp := visitMass_pos d ht
  have hi {U : ℕ → Ω → κ → ℤ} (hu : ∀ j ∈ Icc 1 T, Measurable (U j)) (a : ι) :
      Integrable (countAt U (k a) (w a) T) μ := by
    simpa only [pow_one] using countAt_integrable (μ := μ) hu (k a) (w a) 1
  have ha {U : ℕ → Ω → κ → ℤ} (hu : ∀ j ∈ Icc 1 T, Measurable (U j)) :
      Integrable (combined U k w T) μ := by
    simpa only [pow_one] using combined_integrable (μ := μ) hu k w 1
  have hd := fun (a : ι) (_ : a ∈ univ) ↦ ((hi hz a).sub (hi hy a)).abs
  have hl : (∫ z, |combined Z k w T z - combined Y k w T z| ∂μ) ≤
      Fintype.card ι * (√(visitMass d T) * B) := by
    refine (integral_mono ((ha hz).sub (ha hy)).abs (integrable_finsetSum _ hd) ?_).trans ?_
    · intro z
      change |combined Z k w T z - combined Y k w T z| ≤
        ∑ a, |countAt Z (k a) (w a) T z - countAt Y (k a) (w a) T z|
      rw [combined,combined,← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    · rw [integral_finsetSum _ hd]
      simpa using sum_le_card_nsmul univ _ _ (fun a _ ↦ h a)
  simp only [combinedRatio,← sub_div,abs_div,abs_of_pos hp,integral_div]
  refine (div_le_div_of_nonneg_right hl hp.le).trans_eq ?_
  rw [div_eq_div_iff hp.ne' (by positivity)]
  calc
    _ = (Fintype.card ι * B) * (√(visitMass d T) * √(visitMass d T)) := by ring
    _ = _ := by rw [mul_self_sqrt hp.le]

end Occupation

end
end
end PolynomialVisits
