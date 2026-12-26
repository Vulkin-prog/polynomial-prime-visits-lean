module

public import PolynomialVisits.LatticeInversion
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Characteristic function of the projected product of nonnegative Poisson parameters -/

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
open ProbabilityTheory

theorem scalar_wave (s : ℝ≥0) (v : ℝ) :
    (∫ n : ℕ, wave (n*v) ∂poissonMeasure s) =
      Complex.exp (((s:ℝ):ℂ) * (wave v - 1)) := by
  let z := ((s:ℝ):ℂ) * wave v
  have he (n : ℕ) : wave (n*v) = wave v ^ n := by
    unfold wave
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_left_comm,Complex.exp_natCast_mul]
  rw [integral_poissonMeasure]
  have hs : (∑' n : ℕ, z^n / (n.factorial:ℂ)) = Complex.exp z :=
    (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq.trans (congrFun Complex.exp_eq_exp_ℂ z).symm
  rw [show ((s:ℝ):ℂ) * (wave v - 1) = ((-(s:ℝ):ℝ):ℂ) + z by unfold z; push_cast; ring,
    Complex.exp_add,← Complex.ofReal_exp,← hs,← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [he,Complex.real_smul]
  unfold z
  push_cast
  ring

omit [DecidableEq κ] in
theorem product_wave (φ : (ι → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (x : ι → ℕ) :
    wave (toRealVec (φ (asInt x)) ⬝ᵥ y) = ∏ i, wave ((x i:ℝ)*angle φ y i) := by
  rw [← realImage_int,angle_dot,wave_product]
  simp [toRealVec,asInt]

omit [DecidableEq κ] in
theorem characteristic_series (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (y : κ → ℝ) :
    (∑' x : ι → ℕ, (poissonWeight t x:ℂ) * wave (toRealVec (φ (asInt x)) ⬝ᵥ y)) =
    Complex.exp (∑ i, ((t i:ℝ):ℂ) * (wave (angle φ y i)-1)) := by
  let f (x : ι → ℕ) := wave (toRealVec (φ (asInt x)) ⬝ᵥ y)
  have hi : Integrable f (Measure.pi (fun i ↦ poissonMeasure (t i))) :=
    Integrable.of_bound .of_discrete 1 (Eventually.of_forall fun x ↦ (wave_norm _).le)
  have he := integral_countable hi
  simp only [f,weight_pi,Complex.real_smul] at he
  rw [← he,Complex.exp_sum]
  simp_rw [product_wave]
  rw [integral_fintype_prod_eq_prod (f := fun i n ↦ wave ((n:ℕ)*angle φ y i))]
  simp_rw [scalar_wave]

omit [DecidableEq κ] in
theorem shifted_series (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (k : κ → ℤ) (y : κ → ℝ) :
    (∑' x : ι → ℕ, (poissonWeight t x:ℂ) * wave (toRealVec (φ (asInt x) - k) ⬝ᵥ y)) =
      Complex.exp (poissonLog φ t k y) := by
  rw [poissonLog,Complex.exp_sub,← characteristic_series,div_eq_mul_inv,← tsum_mul_right]
  refine tsum_congr fun x ↦ ?_
  have h : toRealVec (φ (asInt x) - k) = toRealVec (φ (asInt x)) - toRealVec k := by
    ext a
    simp [toRealVec]
  rw [h,sub_dotProduct,wave,Complex.ofReal_sub,mul_sub,Complex.exp_sub,div_eq_mul_inv,← mul_assoc]
  rfl

end
end
end PolynomialVisits
