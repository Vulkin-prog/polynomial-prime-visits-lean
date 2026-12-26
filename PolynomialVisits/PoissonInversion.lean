module

public import PolynomialVisits.ProductTransform
public import PolynomialVisits.Unweighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier inversion on each fiber with absolute justification of the interchange -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Matrix
open Complex (I)
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ} {b : ι → ℝ} {x y : κ → ℝ}
  {t : ι → ℝ≥0} {u B D : ℝ} {k : κ → ℤ}

omit [DecidableEq κ] in
theorem cutWave_integrable (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (k : κ → ℤ) :
    Integrable (cutWave φ t k) := by
  apply IntegrableOn.integrable_indicator _ (cube_measurable κ)
  apply ContinuousOn.integrableOn_compact (cube_compact κ)
  apply Continuous.continuousOn
  unfold poissonLog wave angle dotProduct
  fun_prop

omit [DecidableEq κ] in
theorem cutWave_integral (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (k : κ → ℤ) :
    (∫ y, cutWave φ t k y) =
      (((2*π)^Fintype.card κ * pushMass φ (qMass t) k:ℝ):ℂ) := by
  let f (x : ι → ℕ) (y : κ → ℝ) :=
    (poissonWeight t x:ℂ) * wave (toRealVec (φ (asInt x) - k) ⬝ᵥ y)
  have hi (x) : IntegrableOn (f x) (fundamentalCube κ) := by
    apply ContinuousOn.integrableOn_compact (cube_compact κ)
    apply Continuous.continuousOn
    unfold f wave dotProduct
    fun_prop
  have hs : Summable (fun x ↦ ∫ y in fundamentalCube κ, ‖f x y‖) := by
    have hh := (poissonWeight_hasSum t).summable.mul_left (volume.real (fundamentalCube κ))
    refine hh.congr fun x ↦ ?_
    simp only [f,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (poissonWeight_nonneg t x),setIntegral_const,smul_eq_mul]
  rw [cutWave,integral_indicator (cube_measurable _),
    ← show (fun y ↦ ∑' x, f x y) = (fun y ↦ Complex.exp (poissonLog φ t k y)) from
      funext (shifted_series φ t k),
    ← integral_tsum_of_summable_integral_norm hi hs,
    ← push_product, pushMass,_root_.tsum_subtype,Complex.ofReal_mul,Complex.ofReal_tsum,← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  unfold f
  rw [integral_const_mul,cube_inversion,Set.indicator_apply]
  by_cases hx : φ (asInt x) = k <;> simp [sub_eq_zero,hx,mul_comm]

omit [DecidableEq κ] in
theorem cutWave_scale (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (u : ℝ) (k : κ → ℤ) :
    (∫ x, cutWave φ t k ((√u)⁻¹ • x)) =
      (((2*π)^Fintype.card κ * (√u^Fintype.card κ * pushMass φ (qMass t) k):ℝ):ℂ) := by
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ (sqrt_nonneg _),
    cutWave_integral,Module.finrank_pi,Complex.real_smul,← Complex.ofReal_mul,mul_left_comm]

end
end
end PolynomialVisits
