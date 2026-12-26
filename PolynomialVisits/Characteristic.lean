module

public import PolynomialVisits.Coercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Poisson and Gaussian logarithms for lattice Fourier inversion -/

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

def poissonLog (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (k : κ → ℤ) (y : κ → ℝ) :=
  (∑ i, ((t i:ℝ):ℂ) * (wave (angle φ y i) - 1)) - I * ((toRealVec k ⬝ᵥ y:ℝ):ℂ)

def normalLog (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (u : ℝ) (k : κ → ℤ) (y : κ → ℝ) :=
  (∑ i, ((b i*u:ℝ):ℂ) * (I * (angle φ y i:ℂ) - (angle φ y i:ℂ)^2/2)) -
    I * ((toRealVec k ⬝ᵥ y:ℝ):ℂ)

def modelOffset (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (u : ℝ) (k : κ → ℤ) :=
  (√u)⁻¹ • (u • realImage φ b - toRealVec k)

def normalProfile (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (u : ℝ) (k : κ → ℤ) :=
  gaussValue (diffusion φ b) (modelOffset φ b u k)

omit [DecidableEq κ] in
theorem normalLog_eq (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (u : ℝ)
    (k : κ → ℤ) (y : κ → ℝ) :
    normalLog φ b u k y = -((u * (y ⬝ᵥ (diffusion φ b *ᵥ y)) : ℝ):ℂ)/2 +
      I * ((((u • realImage φ b - toRealVec k) ⬝ᵥ y):ℝ):ℂ) := by
  rw [normalLog,diffusion_form,sub_dotProduct,smul_dotProduct,smul_eq_mul,angle_dot]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow]
  rw [mul_sub,← add_sub_assoc]
  congr 1
  simp only [neg_div,mul_sum,Finset.sum_div,← sum_neg_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq κ] in
theorem normalLog_scale (hu : 0 < u) (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ)
    (k : κ → ℤ) (x : κ → ℝ) :
    Complex.exp (normalLog φ b u k ((√u)⁻¹ • x)) =
      gaussKernel (diffusion φ b) (modelOffset φ b u k) x := by
  rw [normalLog_eq,gaussKernel,modelOffset,mulVec_smul,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,smul_dotProduct]
  simp only [smul_eq_mul]
  have he (z : ℝ) : u * ((√u)⁻¹ * ((√u)⁻¹ * z)) = z := by
    field_simp
    rw [sq_sqrt hu.le]
  rw [he]

omit [DecidableEq κ] in
theorem normalLog_real (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (u : ℝ)
    (k : κ → ℤ) (y : κ → ℝ) :
    (normalLog φ b u k y).re = -(u * (∑ i, b i * (angle φ y i)^2))/2 := by
  rw [normalLog_eq,diffusion_form]
  simp [Complex.mul_re,sq]

omit [DecidableEq κ] in
theorem poissonLog_real (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0)
    (k : κ → ℤ) (y : κ → ℝ) :
    (poissonLog φ t k y).re = ∑ i, (t i:ℝ) * (cos (angle φ y i) - 1) := by
  simp [poissonLog,Complex.re_sum,Complex.mul_re]

end
end
end PolynomialVisits
