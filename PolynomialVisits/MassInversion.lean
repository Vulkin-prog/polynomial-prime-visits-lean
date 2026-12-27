module

public import PolynomialVisits.SliceCharacter
public import PolynomialVisits.LocalGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier inversion on the coupled countable space -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Matching
open Matrix MeasureTheory Filter Valuations
open scoped NNReal Topology

variable {α κ : Type*} [Fintype κ] {μ : α → ℝ} {Y : α → κ → ℤ}
    {k h : κ → ℤ} {x y m : κ → ℝ} {V : Matrix κ κ ℝ} {τ d C w : ℝ}

def phaseAt (μ : α → ℝ) (Y : α → κ → ℤ) (y : κ → ℝ) :=
  charValue μ (fun z ↦ toRealVec (Y z) ⬝ᵥ y)

def shiftedAt (μ : α → ℝ) (Y : α → κ → ℤ) (k : κ → ℤ) :=
  (fundamentalCube κ).indicator
    (fun y ↦ phaseAt μ Y y * wave (-(toRealVec k ⬝ᵥ y)))

theorem shifted_series (μ : α → ℝ) (Y : α → κ → ℤ) (k : κ → ℤ) (y : κ → ℝ) :
    (∑' z, (μ z:ℂ) * wave (toRealVec (Y z - k) ⬝ᵥ y)) =
      phaseAt μ Y y * wave (-(toRealVec k ⬝ᵥ y)) := by
  rw [phaseAt,charValue,←tsum_mul_right]
  refine tsum_congr fun z ↦ ?_
  have he : toRealVec (Y z-k) = toRealVec (Y z) - toRealVec k := by
    ext a
    simp [toRealVec]
  rw [he,sub_dotProduct,sub_eq_add_neg,wave_add,mul_assoc]

theorem Weight.continuous_phase (hw : Weight μ) (Y : α → κ → ℤ) :
    Continuous (phaseAt μ Y) := by
  apply continuous_tsum (u := μ)
  · intro z
    unfold wave dotProduct
    fun_prop
  · exact hw.sum
  · intro z y
    simp [Real.norm_of_nonneg (hw.pos z)]

theorem Weight.shifted_integrable (hw : Weight μ) (Y : α → κ → ℤ) (k : κ → ℤ) :
    Integrable (shiftedAt μ Y k) := by
  apply IntegrableOn.integrable_indicator _ (cube_measurable κ)
  apply ContinuousOn.integrableOn_compact (cube_compact κ)
  apply Continuous.continuousOn
  have hc := hw.continuous_phase Y
  unfold wave dotProduct
  fun_prop

variable [Countable α]

theorem Weight.inversion (hw : Weight μ) (Y : α → κ → ℤ) (k : κ → ℤ) :
    (∫ y, shiftedAt μ Y k y) =
      (((2*π)^Fintype.card κ * prob μ (fun z ↦ Y z = k):ℝ):ℂ) := by
  let f (z : α) (y : κ → ℝ) := (μ z:ℂ) * wave (toRealVec (Y z - k) ⬝ᵥ y)
  have hi (z) : IntegrableOn (f z) (fundamentalCube κ) := by
    apply ContinuousOn.integrableOn_compact (cube_compact κ)
    apply Continuous.continuousOn
    unfold f wave dotProduct
    fun_prop
  have hs : Summable (fun z ↦ ∫ y in fundamentalCube κ, ‖f z y‖) := by
    refine (hw.sum.mul_left (volume.real (fundamentalCube κ))).congr fun z ↦ ?_
    simp only [f,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (hw.pos z),setIntegral_const,smul_eq_mul]
  rw [shiftedAt,integral_indicator (cube_measurable _),
    ← show (fun y ↦ ∑' z, f z y) = (fun y ↦ phaseAt μ Y y * wave (-(toRealVec k ⬝ᵥ y)))
      from funext (shifted_series μ Y k),
    ← integral_tsum_of_summable_integral_norm hi hs,
    prob,Complex.ofReal_mul,Complex.ofReal_tsum,←tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  unfold f
  rw [integral_const_mul,cube_inversion]
  by_cases hz : Y z = k <;> simp [Matching.part,sub_eq_zero,hz,mul_comm]

theorem Weight.scaled_inversion (hw : Weight μ) (Y : α → κ → ℤ) (τ : ℝ) (k : κ → ℤ) :
    (∫ x, shiftedAt μ Y k ((√τ)⁻¹ • x)) =
      (((2*π)^Fintype.card κ * (√τ^Fintype.card κ * prob μ (fun z ↦ Y z = k)):ℝ):ℂ) := by
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ (sqrt_nonneg _),
    hw.inversion,Module.finrank_pi,Complex.real_smul,←Complex.ofReal_mul,mul_left_comm]

end Matching

end
end
end PolynomialVisits
