module

public import PolynomialVisits.PoissonInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected lattice Poisson local limit theorem with uniform square-root remainder -/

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

def gaussianPrice (φ : (ι → ℤ) →+ (κ → ℤ)) (l : κ → ι → ℤ) (B D : ℝ) :=
  |∫ x, fourierCost φ l B D x| / (2*π)^Fintype.card κ

theorem Lifts.local_gaussian (hl : Lifts φ l) (hr : LinearRange b t u B D)
    (k : κ → ℤ) :
    √u * |√u ^ Fintype.card κ * pushMass φ (qMass t) k - normalProfile φ b u k| ≤
      gaussianPrice φ l B D := by
  let f (x : κ → ℝ) := cutWave φ t k ((√u)⁻¹ • x)
  let g := gaussKernel (diffusion φ b) (modelOffset φ b u k)
  have hu := zero_lt_one.trans_le hr.start
  have hp := Real.pi_pos
  have hd := diffusion_pos (φ := φ) (fun y ↦ ⟨liftVector l y,hl.map y⟩) hr.slope
  have hi : Integrable f := (cutWave_integrable φ t k).comp_smul (by positivity)
  have hg : Integrable g := gaussKernel_integrable hd _
  have hh : ‖(∫ x, f x) - (∫ x, g x)‖ ≤ (∫ x, fourierCost φ l B D x) / √u := by
    rw [← integral_sub hi hg,← integral_div]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono (hi.sub hg).norm ((fourierCost_integrable φ l B D).div_const _)
      (hl.fourier_error hr k)
  unfold f g at hh
  rw [cutWave_scale,gaussKernel_integral hd,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2*π)^Fintype.card κ)] at hh
  rw [normalProfile,gaussianPrice,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (((le_div_iff₀ (by positivity)).mp hh).trans (le_abs_self _))
  ring

/-- (pcllt) including small times and zero Poisson parameters. Neither
the slope vector, the target level nor the time enter the constant. -/
theorem pcllt (hφ : Function.Surjective φ) (B D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b t u}, LinearRange b t u B D → ∀ k,
      √u * |√u ^ Fintype.card κ * pushMass φ (qMass t) k - normalProfile φ b u k| ≤ C := by
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  exact ⟨gaussianPrice φ l B D,by unfold gaussianPrice; positivity,
    fun hr k ↦ hl.local_gaussian hr k⟩

theorem normalProfile_formula (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ)
    (hu : 0 < u) (k : κ → ℤ) :
    let V := diffusion φ b
    let r := toRealVec k - u • realImage φ b
    normalProfile φ b u k =
      exp (-(r ⬝ᵥ (V⁻¹ *ᵥ r)) / (2*u)) / (√(2*π)^Fintype.card κ * √V.det) := by
  dsimp only [normalProfile,gaussValue,modelOffset]
  rw [← neg_sub (toRealVec k) (u • realImage φ b),mulVec_smul,mulVec_neg,
    smul_dotProduct,dotProduct_smul,neg_dotProduct,dotProduct_neg,neg_neg]
  simp only [smul_eq_mul]
  congr 2
  field_simp
  rw [sq_sqrt hu.le]
  ring

end
end
end PolynomialVisits
