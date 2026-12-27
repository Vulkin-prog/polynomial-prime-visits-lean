module

public import PolynomialVisits.RealFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Atom and translation bounds from the modulus of the characteristic function -/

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

variable (Q : FourierControl μ Y m V τ d C w)

def kernelPrice (κ : Type*) [Fintype κ] (d : ℝ) (n : ℕ) :=
  |∫ x : κ → ℝ, ‖x‖^n * exp (-(d*‖x‖^2))| / (2*π)^Fintype.card κ

theorem kernelPrice_nonneg (κ : Type*) [Fintype κ] (d : ℝ) (n : ℕ) :
    0 ≤ kernelPrice κ d n := by unfold kernelPrice; positivity

theorem inner_le (x y : κ → ℝ) : |x ⬝ᵥ y| ≤ tiltRadius x * ‖y‖ := by
  rw [dotProduct,tiltRadius,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm y i) (abs_nonneg _)

include Q in
theorem FourierControl.shift_bound (x : κ → ℝ) (k : κ → ℤ) :
    ‖shiftedAt μ Y k ((√τ)⁻¹ • x)‖ ≤ exp (-(d * ‖x‖^2)) := by
  rw [shiftedAt]
  by_cases hx : ‖(√τ)⁻¹ • x‖ ≤ π
  · rw [Set.indicator_of_mem (show (√τ)⁻¹ • x ∈ fundamentalCube κ from hx),
      norm_mul,wave_norm,mul_one]
    obtain ⟨_,_,he⟩ := Q.estimate _ hx
    have hh := he.left
    rwa [mul_assoc,scaled_square (zero_lt_one.trans_le Q.duration)] at hh
  · rw [Set.indicator_of_notMem (show (√τ)⁻¹ • x ∉ fundamentalCube κ from hx),norm_zero]
    exact (exp_pos _).le

include Q in
theorem FourierControl.shift_diff (x : κ → ℝ) (k h : κ → ℤ) :
    ‖shiftedAt μ Y k ((√τ)⁻¹ • x) - shiftedAt μ Y h ((√τ)⁻¹ • x)‖ ≤
      (tiltRadius (toRealVec h - toRealVec k) / √τ) * (‖x‖ * exp (-(d * ‖x‖^2))) := by
  have hp := radius_pos (toRealVec h-toRealVec k)
  have ht := zero_lt_one.trans_le Q.duration
  let y := (√τ)⁻¹ • x
  by_cases hx : ‖y‖ ≤ π
  · have hm : y ∈ fundamentalCube κ := hx
    rw [shiftedAt,shiftedAt,Set.indicator_of_mem hm,Set.indicator_of_mem hm,←mul_sub,norm_mul]
    obtain ⟨_,_,he⟩ := Q.estimate y hx
    have hh := he.left
    rw [mul_assoc,show τ * ‖y‖^2 = ‖x‖^2 from scaled_square ht x] at hh
    refine le_trans (mul_le_mul hh (wave_dist ..) (norm_nonneg _) (exp_pos _).le) ?_
    rw [neg_sub_neg,←sub_dotProduct]
    refine le_trans (mul_le_mul_of_nonneg_left (inner_le _ _) (exp_pos _).le) ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  · rw [shiftedAt,shiftedAt,Set.indicator_of_notMem (show y ∉ fundamentalCube κ from hx),
      Set.indicator_of_notMem (show y ∉ fundamentalCube κ from hx),sub_self,norm_zero]
    positivity

include Q in
theorem FourierControl.peak [Countable α] (k : κ → ℤ) :
    √τ^Fintype.card κ * prob μ (fun z ↦ Y z = k) ≤ kernelPrice κ d 0 := by
  let f (x : κ → ℝ) := shiftedAt μ Y k ((√τ)⁻¹ • x)
  have ht := zero_lt_one.trans_le Q.duration
  have hi : Integrable f := (Q.wt.shifted_integrable Y k).comp_smul (by positivity)
  have he := (norm_integral_le_integral_norm f).trans (integral_mono hi.norm
    (sup_moment κ Q.rate 0) (fun x ↦ by simpa [f] using Q.shift_bound x k))
  unfold f at he
  rw [Q.wt.scaled_inversion,Complex.norm_real,Real.norm_eq_abs] at he
  rw [kernelPrice,le_div_iff₀ (by positivity),mul_comm]
  exact ((le_abs_self _).trans he).trans (le_abs_self _)

include Q in
theorem FourierControl.translation [Countable α] (k h : κ → ℤ) :
    √τ * (√τ^Fintype.card κ * |prob μ (fun z ↦ Y z = k) - prob μ (fun z ↦ Y z = h)|) ≤
      tiltRadius (toRealVec h - toRealVec k) * kernelPrice κ d 1 := by
  let f (k : κ → ℤ) (x : κ → ℝ) := shiftedAt μ Y k ((√τ)⁻¹ • x)
  have ht := zero_lt_one.trans_le Q.duration
  have hi (k : κ → ℤ) : Integrable (f k) :=
    (Q.wt.shifted_integrable Y k).comp_smul (by positivity)
  let a := tiltRadius (toRealVec h - toRealVec k)
  have hp := radius_pos (toRealVec h-toRealVec k)
  have he := (norm_integral_le_integral_norm (fun x ↦ f k x - f h x)).trans
    (integral_mono ((hi k).sub (hi h)).norm ((sup_moment κ Q.rate 1).const_mul (a/√τ))
      (fun x ↦ by simpa only [f,pow_one] using Q.shift_diff x k h))
  rw [integral_sub (hi k) (hi h),integral_const_mul] at he
  unfold f at he
  rw [Q.wt.scaled_inversion,Q.wt.scaled_inversion,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,←mul_sub,←mul_sub,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < (2*π)^Fintype.card κ),
    abs_of_pos (by positivity : 0 < √τ ^ Fintype.card κ)] at he
  rw [kernelPrice,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have he' := he.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by unfold a; positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he'
  exact le_trans (le_of_eq (by ring)) he'

end Matching

end
end
end PolynomialVisits
