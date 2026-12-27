module

public import PolynomialVisits.SmoothAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A second spatial difference estimate on every lattice -/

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


theorem shifted_add (μ : α → ℝ) (Y : α → κ → ℤ) (k h : κ → ℤ) (y : κ → ℝ) :
    shiftedAt μ Y (k+h) y = shiftedAt μ Y k y * wave (-(toRealVec h ⬝ᵥ y)) := by
  by_cases hy : y ∈ fundamentalCube κ
  · have he : toRealVec (k+h) = toRealVec k + toRealVec h := by ext; simp [toRealVec]
    simp only [shiftedAt, Set.indicator_of_mem hy,he,add_dotProduct,neg_add,wave_add,mul_assoc]
  simp [shiftedAt,hy]

include Q in
theorem FourierControl.curve (x : κ → ℝ) (k h : κ → ℤ) :
    let f b := shiftedAt μ Y b ((√τ)⁻¹ • x)
    ‖f k - f (k-h) - (f (k+h) - f k)‖ ≤
      (tiltRadius (toRealVec h) / √τ)^2 * (‖x‖^2 * exp (-(d*‖x‖^2))) := by
  intro f
  let y := (√τ)⁻¹ • x
  let w := wave (-(toRealVec h ⬝ᵥ y))
  have he : f (k+h) - f k = (f k - f (k-h)) * w := by
    have hh : f k = f (k-h)*w := by
      simpa only [sub_add_cancel] using shifted_add μ Y (k-h) h y
    rw [sub_mul,←hh]
    exact congrArg (· - f k) (shifted_add ..)
  have ht := zero_lt_one.trans_le Q.duration
  have hw : ‖1-w‖ ≤ (tiltRadius (toRealVec h)/√τ) * ‖x‖ := by
    have hh := wave_dist 0 (-(toRealVec h ⬝ᵥ y))
    rw [wave_zero,zero_sub,neg_neg] at hh
    refine hh.trans ((inner_le _ _).trans ?_)
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  have hv := Q.shift_diff x (k-h) k
  rw [show toRealVec k - toRealVec (k-h) = toRealVec h by ext; simp [toRealVec],
    norm_sub_rev] at hv
  rw [he,←mul_one_sub,norm_mul]
  exact (mul_le_mul hv hw (norm_nonneg _) (by
    have hp := radius_pos (toRealVec h)
    positivity)).trans_eq (by ring)

include Q in
theorem FourierControl.curvature [Countable α] (k h : κ → ℤ) :
    let p b := prob μ (fun z ↦ Y z = b)
    τ * (√τ^Fintype.card κ * |p k - p (k-h) - (p (k+h) - p k)|) ≤
      tiltRadius (toRealVec h)^2 * kernelPrice κ d 2 := by
  intro p
  let f (k : κ → ℤ) (x : κ → ℝ) := shiftedAt μ Y k ((√τ)⁻¹ • x)
  have ht := zero_lt_one.trans_le Q.duration
  have hi (k : κ → ℤ) : Integrable (f k) :=
    (Q.wt.shifted_integrable Y k).comp_smul (by positivity)
  let a := tiltRadius (toRealVec h)
  have he := (norm_integral_le_integral_norm
    (fun x ↦ f k x - f (k-h) x - (f (k+h) x - f k x))).trans
    (integral_mono (((hi k).sub (hi _)).sub ((hi _).sub (hi k))).norm
      ((sup_moment κ Q.rate 2).const_mul ((a/√τ)^2)) (fun x ↦ Q.curve x k h))
  have hs (b c) : Integrable (fun x ↦ f b x - f c x) := (hi b).sub (hi c)
  rw [integral_sub (hs _ _) (hs _ _),integral_sub (hi k) (hi _),
    integral_sub (hi _) (hi k),integral_const_mul] at he
  unfold f at he
  simp only [Q.wt.scaled_inversion,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2*π)^Fintype.card κ),
    abs_of_pos (by positivity : 0 < √τ ^ Fintype.card κ)] at he
  rw [kernelPrice,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have he' := he.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))
  rw [div_pow,sq_sqrt ht.le,div_mul_eq_mul_div,le_div_iff₀ ht] at he'
  unfold a at he'
  unfold p
  exact le_trans (le_of_eq (by ring)) he'

end Matching

end
end
end PolynomialVisits
