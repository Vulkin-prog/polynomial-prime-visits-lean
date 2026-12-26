module

public import PolynomialVisits.PoissonInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite weighted sums and lattice inversion -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Matrix
variable {Ω ι κ β : Type*} [Fintype κ]
  {Z : Ω → κ → ℤ} {W : Ω → ℝ} {S : Finset Ω} {c t R : ℝ} {y : κ → ℝ}

def latticePhase (y : κ → ℝ) (z : κ → ℤ) := wave (toRealVec z ⬝ᵥ y)

@[simp] theorem latticePhase_norm (y : κ → ℝ) (z : κ → ℤ) : ‖latticePhase y z‖ = 1 :=
  wave_norm _

@[simp] theorem latticePhase_zero (y : κ → ℝ) : latticePhase y 0 = 1 := by
  simp [latticePhase,toRealVec,dotProduct]

theorem latticePhase_add (y : κ → ℝ) (z w : κ → ℤ) :
    latticePhase y (z+w) = latticePhase y z * latticePhase y w := by
  have he : toRealVec (z+w) = toRealVec z + toRealVec w := by ext;simp [toRealVec]
  rw [latticePhase,he,add_dotProduct,wave_add]
  rfl

theorem latticePhase_sum (y : κ → ℝ) (T : Finset ι) (f : ι → κ → ℤ) :
    latticePhase y (∑ i ∈ T, f i) = ∏ i ∈ T, latticePhase y (f i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih => rw [prod_insert hi,sum_insert hi,latticePhase_add,ih]

def finiteTransform (S : Finset Ω) (W : Ω → ℝ) (Z : Ω → κ → ℤ) (y : κ → ℝ) :=
  ∑ x ∈ S, (W x:ℂ) * latticePhase y (Z x)

def finiteAtom {κ : Type*} (S : Finset Ω) (W : Ω → ℝ) (Z : Ω → κ → ℤ) (k : κ → ℤ) :=
  ∑ x ∈ S, if Z x = k then W x else 0

def truncated (S : Finset Ω) (W : Ω → ℝ) (Z : Ω → κ → ℤ) (k : κ → ℤ) :=
  (fundamentalCube κ).indicator
    (fun y ↦ ∑ x ∈ S, (W x:ℂ) * latticePhase y (Z x-k))

theorem shifted_transform (S : Finset Ω) (W : Ω → ℝ) (Z : Ω → κ → ℤ) (k : κ → ℤ)
    (hy : y ∈ fundamentalCube κ) :
    ‖truncated S W Z k y‖ = ‖finiteTransform S W Z y‖ := by
  rw [truncated,Set.indicator_of_mem hy]
  simp only [sub_eq_add_neg,latticePhase_add,←mul_assoc,←sum_mul,norm_mul,latticePhase_norm,
    mul_one,finiteTransform]

theorem truncated_scale (S : Finset Ω) (W : Ω → ℝ) (Z : Ω → κ → ℤ) (k : κ → ℤ) (t : ℝ) :
    (∫ x, truncated S W Z k ((√t)⁻¹ • x)) =
      (((2*π)^Fintype.card κ * (√t^Fintype.card κ * finiteAtom S W Z k):ℝ):ℂ) := by
  have hi (x : Ω) (_ : x ∈ S) :
      IntegrableOn (fun y ↦ (W x : ℂ) * latticePhase y (Z x-k)) (fundamentalCube κ) := by
    apply ContinuousOn.integrableOn_compact (cube_compact κ)
    apply Continuous.continuousOn
    unfold latticePhase wave dotProduct
    fun_prop
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ (sqrt_nonneg _),Module.finrank_pi,
    truncated,integral_indicator (cube_measurable κ),integral_finsetSum S hi,
    Complex.real_smul,mul_left_comm ((2*π)^Fintype.card κ),Complex.ofReal_mul,
    finiteAtom]
  congr 1
  rw [mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold latticePhase
  rw [integral_const_mul,cube_inversion]
  by_cases hx : Z x = k <;> simp [sub_eq_zero,hx,mul_comm]

def smoothing (κ : Type*) [Fintype κ] (c : ℝ) :=
  |∫ x : κ → ℝ, exp (-(c*‖x‖^2))| / (2*π)^Fintype.card κ

theorem smoothing_nonneg (κ : Type*) [Fintype κ] (c : ℝ) :
    0 ≤ smoothing κ c := by unfold smoothing; positivity

theorem finite_peak (hc : 0 < c) (ht : 0 < t) (hR : 0 ≤ R)
    (he : ∀ y, ‖y‖ ≤ π → ‖finiteTransform S W Z y‖ ≤ R * exp (-(c*t*‖y‖^2)))
    (k : κ → ℤ) :
    √t ^ Fintype.card κ * finiteAtom S W Z k ≤ R * smoothing κ c := by
  let f (x : κ → ℝ) := truncated S W Z k ((√t)⁻¹ • x)
  let g (x : κ → ℝ) := R * exp (-(c*‖x‖^2))
  have hi : Integrable (truncated S W Z k) := by
    apply IntegrableOn.integrable_indicator _ (cube_measurable κ)
    apply ContinuousOn.integrableOn_compact (cube_compact κ)
    apply Continuous.continuousOn
    unfold latticePhase wave dotProduct
    fun_prop
  have hf : Integrable f := hi.comp_smul (by positivity)
  have hg : Integrable g := (gaussian_sup_integrable κ hc).const_mul R
  have h (x : κ → ℝ) : ‖f x‖ ≤ g x := by
    by_cases hx : (√t)⁻¹ • x ∈ fundamentalCube κ
    · unfold f
      rw [shifted_transform S W Z k hx]
      refine (he _ hx).trans_eq ?_
      unfold g
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (√t)⁻¹),mul_pow,inv_pow,
        sq_sqrt ht.le]
      have h' : c*t*(t⁻¹*‖x‖^2) = c*‖x‖^2 := by field_simp
      rw [h']
    · rw [show f x = 0 from Set.indicator_of_notMem hx _,norm_zero]
      exact mul_nonneg hR (exp_pos _).le
  have hh := (norm_integral_le_integral_norm f).trans (integral_mono hf.norm hg h)
  change ‖∫ x, truncated S W Z k ((√t)⁻¹ • x)‖ ≤ ∫ x : κ → ℝ, R * exp (-(c*‖x‖^2)) at hh
  rw [truncated_scale,Complex.norm_real,Real.norm_eq_abs,integral_const_mul] at hh
  rw [smoothing,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hR))

end
end
end PolynomialVisits
