module

public import PolynomialVisits.MassInversion
public import PolynomialVisits.PoolDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Gaussian comparison with the first-order phase left free -/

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

structure FourierControl (μ : α → ℝ) (Y : α → κ → ℤ) (m : κ → ℝ)
    (V : Matrix κ κ ℝ) (τ d C w : ℝ) : Prop where
  wt : Weight μ
  duration : 1 ≤ τ
  rate : 0 < d
  cost : 0 ≤ C
  drift : 1 ≤ w
  drift_sq : w^2 ≤ 50 * √τ
  symm : V.IsHermitian
  estimate : ∀ y : κ → ℝ, ‖y‖ ≤ π → ∃ a : ℝ,
    |a - τ * (m ⬝ᵥ y)| ≤ C * w * ‖y‖ ∧
    Damped (phaseAt μ Y y)
      (Complex.exp (normalExponent a (τ * (y ⬝ᵥ (V *ᵥ y)))))
      (d * τ * ‖y‖^2) (C * (w * ‖y‖^2 + τ * ‖y‖^3))

variable (Q : FourierControl μ Y m V τ d C w)

include Q in
theorem FourierControl.form (x : κ → ℝ) : d*‖x‖^2 ≤ (x ⬝ᵥ (V *ᵥ x))/2 := by
  by_cases hx : x = 0
  · simp [hx]
  have ht := zero_lt_one.trans_le Q.duration
  have hn := norm_pos_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖ ≤ π := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
    linarith [one_le_pi_div_two]
  obtain ⟨a,_,he⟩ := Q.estimate _ hu
  have hr := he.right
  rw [Complex.norm_exp,normal_real,exp_le_exp,neg_le_neg_iff,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ‖x‖⁻¹),
    mulVec_smul,smul_dotProduct,dotProduct_smul] at hr
  simp only [smul_eq_mul] at hr
  apply le_of_mul_le_mul_left _ (show 0 < τ * (‖x‖⁻¹)^2 by positivity)
  convert hr using 1 <;> ring

include Q in
theorem FourierControl.positive : V.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos Q.symm
  intro x hx
  rw [star_trivial]
  linarith [Q.form x,mul_pos Q.rate (sq_pos_of_pos (norm_pos_iff.mpr hx))]

include Q in
theorem FourierControl.outside (u x : κ → ℝ) :
    ‖gaussKernel V u x‖ ≤ exp (-(d*‖x‖^2)) := by
  rw [gaussKernel,Complex.norm_exp,exp_le_exp]
  simp
  linarith [Q.form x]

def center (τ : ℝ) (m : κ → ℝ) (k : κ → ℤ) :=
  (√τ)⁻¹ • (τ • m - toRealVec k)

theorem gaussian_scale (ht : 0 < τ) (m : κ → ℝ) (V : Matrix κ κ ℝ)
    (k : κ → ℤ) (x : κ → ℝ) :
    let y := (√τ)⁻¹ • x
    Complex.exp (normalExponent (τ * (m ⬝ᵥ y)) (τ * (y ⬝ᵥ (V *ᵥ y)))) *
      wave (-(toRealVec k ⬝ᵥ y)) = gaussKernel V (center τ m k) x := by
  dsimp only [normalExponent,wave,gaussKernel,center]
  rw [←Complex.exp_add,mulVec_smul,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,dotProduct_smul,smul_dotProduct,sub_dotProduct,smul_dotProduct]
  simp only [smul_eq_mul]
  have he (z : ℝ) : τ * ((√τ)⁻¹ * ((√τ)⁻¹ * z)) = z := by
    field_simp
    rw [sq_sqrt ht.le]
  rw [he]
  push_cast
  congr 1
  ring

theorem normal_factor (a b : ℝ) :
    Complex.exp (normalExponent a b) = (exp (-(b/2)):ℂ) * wave a := by
  rw [normalExponent,wave,Complex.ofReal_exp,←Complex.exp_add]
  push_cast
  congr 1
  ring

theorem wave_dist (x y : ℝ) : ‖wave x-wave y‖ ≤ |x-y| := by
  rw [show wave x-wave y = (wave (x-y) - 1) * wave y by
    rw [sub_mul,one_mul,←wave_add,sub_add_cancel],norm_mul,wave_norm,mul_one]
  exact chord_le _

theorem real_wave_dist (a b r : ℝ) (hc : b+r = 0) :
    |(wave a * wave r - wave b * wave r).re| ≤ |a-b|^2 := by
  rw [←wave_add,←wave_add,hc,wave_zero,Complex.sub_re,wave_real,Complex.one_re,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  have hh := pow_le_pow_left₀ (chord_nn (a+r)) (chord_le _) 2
  rw [chord_sq] at hh
  rw [show a+r = a-b by linarith] at hh ⊢
  linarith [sq_nonneg |a-b|]

theorem compare_phase {z : ℂ} {a b v r D E U : ℝ} (h : Damped z
    (Complex.exp (normalExponent a v)) D E)
    (hu : 0 ≤ U) (ha : |a-b| ≤ U*w) (hc : w = 1 ∨ b+r = 0) :
    |(z * wave r - Complex.exp (normalExponent b v) * wave r).re| ≤
      (E + (U+(U*w)^2)) * exp (-D) := by
  let z₀ := Complex.exp (normalExponent a v)
  have he : |(z * wave r - z₀ * wave r).re| ≤ E * exp (-D) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [←sub_mul,norm_mul,wave_norm,mul_one]
    exact h.dist
  have ha' : |(wave a * wave r - wave b * wave r).re| ≤ U+(U*w)^2 := by
    rcases hc with hw|hc
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [←sub_mul,norm_mul,wave_norm,mul_one]
      rw [hw,mul_one] at ha
      exact ((wave_dist ..).trans ha).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact ((real_wave_dist _ _ _ hc).trans
        (pow_le_pow_left₀ (abs_nonneg _) ha 2)).trans (le_add_of_nonneg_left hu)
  have hv := h.right
  rw [Complex.norm_exp,normal_real] at hv
  rw [Complex.sub_re,add_mul]
  rw [Complex.sub_re] at he
  refine (abs_sub_le _ (z₀ * wave r).re _).trans (add_le_add he ?_)
  rw [←Complex.sub_re,show z₀ = _ from normal_factor a v,normal_factor b v,
    mul_assoc,mul_assoc _ (wave b),←mul_sub,Complex.re_ofReal_mul,abs_mul,
    abs_of_pos (exp_pos _),mul_comm]
  exact mul_le_mul ha' hv (exp_pos _).le (by positivity)

include Q in
theorem FourierControl.inside (k : κ → ℤ) (hc : w = 1 ∨ τ • m = toRealVec k)
    (hy : ‖y‖ ≤ π) :
    |(shiftedAt μ Y k y -
      Complex.exp (normalExponent (τ * (m ⬝ᵥ y)) (τ * (y ⬝ᵥ (V *ᵥ y)))) *
        wave (-(toRealVec k ⬝ᵥ y))).re| ≤
      (C*(w*‖y‖^2+τ*‖y‖^3) + (C*‖y‖+(C*‖y‖*w)^2)) * exp (-(d*τ*‖y‖^2)) := by
  obtain ⟨a,ha,he⟩ := Q.estimate y hy
  rw [shiftedAt,Set.indicator_of_mem (show y ∈ fundamentalCube κ from hy)]
  rw [mul_right_comm] at ha
  refine compare_phase he (mul_nonneg Q.cost (norm_nonneg _)) ha (hc.imp_right ?_)
  intro ht
  rw [←ht,smul_dotProduct,smul_eq_mul,add_neg_cancel]

end Matching

end
end
end PolynomialVisits
