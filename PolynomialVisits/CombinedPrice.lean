module

public import PolynomialVisits.ModelCurves
public import PolynomialVisits.CountTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform moment bounds for a finite sum of weighted visit counts -/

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

def combinedPrice (ι : Type*) [Fintype ι] (H B : ℝ) (q : ℕ) :=
  (Fintype.card ι * H)^q * (Fintype.card ι * B)

theorem combinedRatio_nonneg (d : ℕ) (Y : ℕ → Ω → κ → ℤ) (k : ι → ℕ → κ → ℤ)
    (hw : ∀ a, ∀ j ∈ Icc 1 T, 0 ≤ w a j ∧ w a j ≤ H) (ω : Ω) :
    0 ≤ combinedRatio d Y k w T ω :=
  div_nonneg (sum_nonneg fun a _ ↦ countAt_nonneg _ _ (fun j hj ↦ (hw a j hj).1) _)
    (visitMass_nonneg ..)

theorem weighted_le (Y : ℕ → Ω → κ → ℤ) (k : ℕ → κ → ℤ) {w : ℕ → ℝ}
    (hw : ∀ j ∈ Icc 1 T, w j ≤ H) (ω : Ω) :
    countAt Y k w T ω ≤ H * countAt Y k 1 T ω := by
  rw [countAt,countAt,mul_sum]
  exact sum_le_sum fun j hj ↦ by
    rw [Pi.one_apply,one_mul]; exact mul_le_mul_of_nonneg_right (hw _ hj) (point_nonneg ..)

theorem combinedRatio_power (d : ℕ) (Y : ℕ → Ω → κ → ℤ) (k : ι → ℕ → κ → ℤ)
    (hw : ∀ a, ∀ j ∈ Icc 1 T, 0 ≤ w a j ∧ w a j ≤ H) (hh : 0 ≤ H) (hq : 0 < q)
    (ω : Ω) : |combinedRatio d Y k w T ω|^q ≤
    (Fintype.card ι * H)^q * ∑ a, ratio d Y (k a) T ω ^ q := by
  rw [abs_of_nonneg (combinedRatio_nonneg d Y k hw ω)]
  by_cases he : (univ : Finset ι).Nonempty
  · obtain ⟨a,ha,hm⟩ := exists_max_image _ (fun a ↦ ratio d Y (k a) T ω) he
    have hu : combinedRatio d Y k w T ω ≤ Fintype.card ι * H * ratio d Y (k a) T ω := by
      rw [combinedRatio,combined,sum_div,mul_assoc]
      have h (b : ι) (hb : b ∈ univ) :
          countAt Y (k b) (w b) T ω / visitMass d T ≤ H * ratio d Y (k a) T ω := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm b hb) hh)
        rw [ratio,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (weighted_le Y (k b) (fun _ hj ↦ (hw b _ hj).2) ω)
          (visitMass_nonneg ..)
      simpa using sum_le_card_nsmul univ _ _ h
    refine (pow_le_pow_left₀ (combinedRatio_nonneg d Y k hw ω) hu q).trans ?_
    rw [mul_pow (Fintype.card ι * H)]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun b _ ↦ pow_nonneg (ratio_nonneg ..) q) ha)
      (by positivity)
  · rw [combinedRatio,combined,not_nonempty_iff_eq_empty.mp he,sum_empty,zero_div,zero_pow hq.ne',
      sum_empty,mul_zero]

variable [MeasurableSpace Ω] [Fintype κ] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem combinedRatio_integrable (hy : ∀ j ∈ Icc 1 T, Measurable (Y j))
    (d : ℕ) (k : ι → ℕ → κ → ℤ) (w : ι → ℕ → ℝ) (q : ℕ) :
    Integrable (fun ω ↦ combinedRatio d Y k w T ω ^ q) μ := by
  simp only [combinedRatio,div_pow]
  exact (combined_integrable hy k w q).div_const _

theorem combinedRatio_bound (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (k : ι → ℕ → κ → ℤ)
    (hw : ∀ a, ∀ j ∈ Icc 1 T, 0 ≤ w a j ∧ w a j ≤ H) (hh : 0 ≤ H) (hq : 0 < q)
    (hb : ∀ a, (∫ ω, ratio d Y (k a) T ω ^ q ∂μ) ≤ B) :
    (∫ ω, |combinedRatio d Y k w T ω| ^ q ∂μ) ≤ combinedPrice ι H B q := by
  have hi := fun (a : ι) (_ : a ∈ univ) ↦ ratio_integrable (μ := μ) hy d (k a) q
  refine (integral_mono ?_ ((integrable_finsetSum _ hi).const_mul _)
    (combinedRatio_power d Y k hw hh hq)).trans ?_
  · simp only [abs_of_nonneg (combinedRatio_nonneg d Y k hw _)]
    exact combinedRatio_integrable hy _ _ _ _
  · rw [integral_const_mul,integral_finsetSum _ hi,combinedPrice]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using sum_le_card_nsmul univ _ B (fun a _ ↦ hb a)

end Occupation

end
end
end PolynomialVisits
