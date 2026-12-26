module

public import PolynomialVisits.GaussianProduct
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The matrix Gaussian integral with the determinant and inverse in the original coordinates -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Matrix
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {V R : Matrix κ κ ℝ}
open Complex (I)

def gaussKernel (V : Matrix κ κ ℝ) (w y : κ → ℝ) :=
  Complex.exp (-((y ⬝ᵥ (V *ᵥ y) : ℝ):ℂ)/2 + I*((w ⬝ᵥ y : ℝ):ℂ))

def gaussValue (V : Matrix κ κ ℝ) (w : κ → ℝ) :=
  exp (-(w ⬝ᵥ (V⁻¹ *ᵥ w))/2) / ((√(2*π))^Fintype.card κ * √V.det)

theorem gaussKernel_whiten (ht : Rᵀ = R) (he : R * R = V) (hd : R.det ≠ 0) (w : κ → ℝ) :
    gaussKernel V w = gaussianWave (R⁻¹ *ᵥ w) ∘ R.mulVecLin := by
  funext y
  rw [Function.comp_apply,mulVecLin_apply,gaussianWave,transformed_square ht he,
    transformed_pair ht hd]
  rfl

theorem gaussKernel_integrable (h : V.PosDef) (w : κ → ℝ) : Integrable (gaussKernel V w) := by
  obtain ⟨R,ht,he,hd,_⟩ := whitening h
  have hc : Continuous R.mulVecLin := R.mulVecLin.continuous_of_finiteDimensional
  rw [gaussKernel_whiten ht he hd,
    ← integrable_map_measure _ hc.measurable.aemeasurable, map_matrix_volume_pi_eq_smul_volume_pi hd]
  · exact (gaussianWave_integrable _).smul_measure ENNReal.ofReal_ne_top
  · rw [map_matrix_volume_pi_eq_smul_volume_pi hd]
    exact ((gaussianWave_integrable _).smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable

theorem gaussKernel_integral (h : V.PosDef) (w : κ → ℝ) :
    (∫ y, gaussKernel V w y) =
      (((2*π)^Fintype.card κ * gaussValue V w:ℝ):ℂ) := by
  obtain ⟨R,ht,he,hd,hs⟩ := whitening h
  have hc : Continuous R.mulVecLin := R.mulVecLin.continuous_of_finiteDimensional
  have ha : AEStronglyMeasurable (gaussianWave (R⁻¹ *ᵥ w)) (volume.map R.mulVecLin) := by
    rw [map_matrix_volume_pi_eq_smul_volume_pi hd]
    exact ((gaussianWave_integrable _).smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
  simp only [gaussKernel_whiten ht he hd,Function.comp_apply]
  rw [← integral_map hc.measurable.aemeasurable ha, map_matrix_volume_pi_eq_smul_volume_pi hd,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),abs_inv,hs,gaussianWave_integral,
    transformed_dual ht he,Complex.real_smul,← Complex.ofReal_mul,Complex.ofReal_inj,gaussValue]
  have hv := h.det_pos
  have hp := Real.pi_pos
  have heq : (2*π)^Fintype.card κ = (√(2*π)^Fintype.card κ)^2 := by
    rw [pow_right_comm,sq_sqrt (by positivity)]
  rw [heq]
  field_simp

end
end
end PolynomialVisits
