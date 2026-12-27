module

public import PolynomialVisits.FourierControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrable uniform error at the saddle or with bounded drift -/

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

def inversionCost (d C : ℝ) (x : κ → ℝ) :=
  (‖x‖ + C*(50*‖x‖^2+‖x‖^3) + (C*‖x‖+50*C^2*‖x‖^2)) * exp (-(d*‖x‖^2))

def inversionPrice (κ : Type*) [Fintype κ] (d C : ℝ) :=
  |∫ x : κ → ℝ, inversionCost d C x| / (2*π)^Fintype.card κ

theorem inversionCost_integrable (κ : Type*) [Fintype κ] (hd : 0 < d) (C : ℝ) :
    Integrable (fun x : κ → ℝ ↦ inversionCost d C x) := by
  have hl := sup_moment κ hd 1
  have hq := sup_moment κ hd 2
  have h₃ := sup_moment κ hd 3
  have hh := (hl.add (((hq.const_mul 50).add h₃).const_mul C)).add
    ((hl.const_mul C).add (hq.const_mul (50*C^2)))
  refine hh.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [inversionCost,Pi.add_apply]
  ring

theorem inversionCost_scale {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hc : 0 ≤ C) (hw : 1 ≤ w) (hs : w^2 ≤ 50*r) :
    (C*(w*(a/r)^2+r^2*(a/r)^3) + (C*(a/r)+(C*(a/r)*w)^2)) * r ≤
      a + C*(50*a^2+a^3) + (C*a+50*C^2*a^2) := by
  have hb : w ≤ 50*r := by nlinarith
  rw [add_mul,add_assoc a]
  refine le_trans ?_ (le_add_of_nonneg_left ha)
  apply add_le_add
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [add_mul]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
        (sq_nonneg _)) hr.le).trans (le_of_eq ?_)
      field_simp
    · field_simp
      exact le_rfl
  · rw [add_mul,mul_pow]
    apply add_le_add
    · field_simp
      exact le_rfl
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
        (sq_nonneg _)) hr.le).trans (le_of_eq ?_)
      field_simp

theorem scaled_square (ht : 0 < τ) (x : κ → ℝ) :
    τ * ‖(√τ)⁻¹ • x‖^2 = ‖x‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,inv_pow,sq_sqrt ht.le]
  field_simp

include Q in
theorem FourierControl.error (k : κ → ℤ) (hc : w = 1 ∨ τ • m = toRealVec k)
    (x : κ → ℝ) :
    |(shiftedAt μ Y k ((√τ)⁻¹ • x) - gaussKernel V (center τ m k) x).re| ≤
      inversionCost d C x / √τ := by
  have ht := zero_lt_one.trans_le Q.duration
  have hp := Q.cost
  have hτ : 0 < √τ := by positivity
  by_cases hx : ‖(√τ)⁻¹ • x‖ ≤ π
  · rw [←gaussian_scale ht]
    refine (Q.inside k hc hx).trans ?_
    rw [mul_assoc d,scaled_square ht,inversionCost,le_div_iff₀ hτ,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div]
    simpa only [sq_sqrt ht.le] using
      inversionCost_scale hτ (norm_nonneg x) Q.cost Q.drift Q.drift_sq
  · rw [shiftedAt,Set.indicator_of_notMem
      (show (√τ)⁻¹ • x ∉ fundamentalCube κ from hx),zero_sub,Complex.neg_re,abs_neg]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div] at hx
    have he : √τ ≤ ‖x‖ := (one_le_div hτ).mp
      (le_trans (by linarith [one_le_pi_div_two] : 1 ≤ π) (le_of_not_ge hx))
    refine ((Complex.abs_re_le_norm _).trans (Q.outside ..)).trans ((le_div_iff₀ hτ).mpr ?_)
    rw [inversionCost,mul_comm _ (√τ)]
    exact mul_le_mul_of_nonneg_right (he.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))) (exp_pos _).le

include Q in
theorem FourierControl.local_limit [Countable α] [DecidableEq κ]
    (k : κ → ℤ) (hc : w = 1 ∨ τ • m = toRealVec k) :
    √τ * |√τ^Fintype.card κ * prob μ (fun z ↦ Y z = k) -
      gaussValue V (center τ m k)| ≤ inversionPrice κ d C := by
  let f (x : κ → ℝ) := shiftedAt μ Y k ((√τ)⁻¹ • x)
  let g := gaussKernel V (center τ m k)
  have ht := zero_lt_one.trans_le Q.duration
  have hp := Real.pi_pos
  have hi : Integrable f := (Q.wt.shifted_integrable Y k).comp_smul (by positivity)
  have hg : Integrable g := gaussKernel_integrable Q.positive _
  have hh : |((∫ x, f x) - (∫ x, g x)).re| ≤ (∫ x : κ → ℝ, inversionCost d C x) / √τ := by
    rw [←integral_sub hi hg,←integral_div]
    change |RCLike.re (K := ℂ) (∫ x, f x - g x)| ≤ _
    rw [←integral_re (f := fun x ↦ f x - g x) (hi.sub hg)]
    refine abs_integral_le_integral_abs.trans ?_
    exact integral_mono (hi.sub hg).re.abs ((inversionCost_integrable κ Q.rate C).div_const _)
      (Q.error k hc)
  unfold f g at hh
  rw [Q.wt.scaled_inversion,gaussKernel_integral Q.positive,←Complex.ofReal_sub,
    Complex.ofReal_re,←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2*π)^Fintype.card κ)] at hh
  rw [inversionPrice,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (((le_div_iff₀ (by positivity)).mp hh).trans (le_abs_self _))
  ring

end Matching

end
end
end PolynomialVisits
