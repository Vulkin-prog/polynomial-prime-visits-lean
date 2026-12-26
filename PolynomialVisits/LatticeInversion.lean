module

public import PolynomialVisits.UniformFourier
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier inversion on the product of the closed fundamental intervals -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Complex (I)
variable {κ : Type*} [Fintype κ] {z : κ → ℤ}

theorem scalar_inversion (a : ℤ) :
    (∫ x in Set.Icc (-π) π, wave (a*x)) = if a = 0 then (2*π:ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  by_cases ha : a = 0
  · subst a
    simp [intervalIntegral.integral_const,Complex.real_smul]
    ring
  have hn : I*(a:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha)
  have he : Complex.exp (I*(a:ℂ)*π) = Complex.exp (I*(a:ℂ)*(-π)) := by
    conv_lhs => rw [show I*(a:ℂ)*π = I*(a:ℂ)*(-π) + a*(2*π*I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [wave,Complex.ofReal_mul,Complex.ofReal_intCast,← mul_assoc,ite_eq_right ha]
  rw [integral_exp_mul_complex hn,Complex.ofReal_neg,he,sub_self,zero_div]

theorem cube_eq (κ : Type*) [Fintype κ] :
    fundamentalCube κ = Set.univ.pi (fun _ : κ ↦ Set.Icc (-π) π) := by
  ext x
  simp [fundamentalCube,pi_norm_le_iff_of_nonneg pi_pos.le,Pi.le_def,Real.norm_eq_abs,abs_le,forall_and]

theorem cube_measurable (κ : Type*) [Fintype κ] : MeasurableSet (fundamentalCube κ) :=
  measurableSet_le measurable_norm measurable_const

theorem cube_compact (κ : Type*) [Fintype κ] : IsCompact (fundamentalCube κ) := by
  rw [cube_eq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem cube_inversion (z : κ → ℤ) :
    (∫ x in fundamentalCube κ, wave (toRealVec z ⬝ᵥ x)) =
      if z = 0 then (2*π:ℂ)^Fintype.card κ else 0 := by
  simp only [toRealVec,dotProduct,wave_product, cube_eq,volume_pi,Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (f := fun a x ↦ wave (z a*x))]
  simp_rw [scalar_inversion]
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  rw [ite_eq_right hz]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

end
end
end PolynomialVisits
