module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import PolynomialVisits.Whitening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier integral of a normalized Gaussian on a real product space -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Complex (I)
variable {κ : Type*} [Fintype κ]

def gaussianWave (w x : κ → ℝ) :=
  Complex.exp (-((x ⬝ᵥ x : ℝ) : ℂ) / 2 + I * ((w ⬝ᵥ x : ℝ) : ℂ))

theorem gaussianWave_formula (w : κ → ℝ) :
    gaussianWave w = fun x ↦ Complex.exp (-(1/2:ℂ) * ∑ i, (x i:ℂ)^2 +
      ∑ i, (I * (w i:ℂ)) * (x i:ℂ)) := by
  funext x
  simp only [gaussianWave,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,
    mul_assoc,sq,← mul_sum]
  congr 1
  ring

theorem gaussianWave_integrable (w : κ → ℝ) : Integrable (gaussianWave w) := by
  rw [gaussianWave_formula]
  exact GaussianFourier.integrable_cexp_neg_mul_sum_add (by norm_num) _

theorem gaussianWave_factor (d : ℕ) :
    ((π:ℂ) / (1/2:ℂ)) ^ ((d:ℂ)/2) = ((√(2*π)^d : ℝ) : ℂ) := by
  have he : √(2*π)^d = (2*π) ^ ((d:ℝ)/2) := by
    rw [sqrt_eq_rpow,← rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [he,Complex.ofReal_cpow (by positivity)]
  push_cast
  ring_nf

theorem gaussianWave_integral (w : κ → ℝ) :
    (∫ x, gaussianWave w x) = ((√(2*π)^Fintype.card κ * exp (-(w ⬝ᵥ w)/2) : ℝ):ℂ) := by
  rw [gaussianWave_formula,GaussianFourier.integral_cexp_neg_mul_sum_add
    (b := (1/2:ℂ)) (by norm_num),gaussianWave_factor,Complex.ofReal_mul,Complex.ofReal_exp]
  congr 2
  simp only [dotProduct,mul_pow,Complex.I_sq,neg_one_mul,sum_neg_distrib,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  simp only [sq]
  ring

end
end
end PolynomialVisits
