module

public import PolynomialVisits.LocalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A second-order comparison for characteristic functions of countable laws -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Matching
open Filter Real
variable {α : Type*} {μ X : α → ℝ} {a b c d r u v w y : ℝ}

def charValue (μ X : α → ℝ) := ∑' z, (μ z:ℂ) * wave (X z)

def normalExponent (a b : ℝ) : ℂ := Complex.I * a - b/2

@[simp] theorem normal_real (a b : ℝ) : (normalExponent a b).re = -(b/2) := by
  simp [normalExponent]

theorem normal_norm (a b : ℝ) : ‖normalExponent a b‖ ≤ |a| + |b| / 2 := by
  refine (norm_sub_le ..).trans ?_
  simp

theorem normal_error (a : ℝ) (hb : 0 ≤ b) :
    ‖Complex.exp (normalExponent a b) - 1 - normalExponent a b‖ ≤
      3 * (|a| + |b|/2)^2 := by
  let z := normalExponent a b
  refine le_trans (b := 3 * ‖z‖^2) ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (normal_norm ..) 2) (by norm_num))
  rcases le_total ‖z‖ 1 with h|h
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  have hz : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp,exp_le_one_iff,normal_real]; linarith
  refine (norm_sub_le ..).trans ?_
  have hu := norm_sub_le (Complex.exp z) 1
  rw [norm_one] at hu
  nlinarith

theorem cubic_wave_bound (x : ℝ) :
    ‖wave x - 1 - normalExponent x (x^2)‖ ≤ (exp 1 + 4) * |x|^3 := by
  by_cases hx : |x| ≤ 1
  · rw [normalExponent,Complex.ofReal_pow]
    refine (wave_cubic x).trans ?_
    rw [mul_comm (|x|^3)]
    exact mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr hx).trans (le_add_of_nonneg_right (by norm_num))) (by positivity)
  have he := normal_norm x (x^2)
  rw [abs_of_nonneg (sq_nonneg x)] at he
  refine (norm_sub_le ..).trans ?_
  have h := norm_sub_le (wave x) 1
  rw [norm_one,wave_norm] at h
  have hh : 1 ≤ |x| := (lt_of_not_ge hx).le
  have hs : |x|^2 ≤ |x|^3 := pow_le_pow_right₀ hh (by decide)
  have ht := mul_nonneg (exp_pos (1:ℝ)).le (pow_nonneg (abs_nonneg x) 3)
  nlinarith [sq_abs x]

theorem Weight.char_hasSum (hw : Weight μ) (X : α → ℝ) :
    HasSum (fun z ↦ (μ z:ℂ) * wave (X z)) (charValue μ X) := by
  refine (Summable.of_norm_bounded hw.sum (fun z ↦ ?_)).hasSum
  rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.pos _)]

theorem Weight.wave_second (hw : Weight μ) (hm : HasSum μ 1)
    (h₁ : HasSum (fun z ↦ μ z * X z) a)
    (h₂ : HasSum (fun z ↦ μ z * (X z)^2) b)
    (h₃ : Moment μ (fun z ↦ |X z|^3) c) :
    ‖charValue μ X - 1 - normalExponent a b‖ ≤ (exp 1 + 4) * c := by
  have he := ((hw.char_hasSum X).sub (Complex.hasSum_ofReal.mpr hm)).sub
    (((Complex.hasSum_ofReal.mpr h₁).mul_left Complex.I).sub
      ((Complex.hasSum_ofReal.mpr h₂).div_const 2))
  rw [Complex.ofReal_one] at he
  unfold normalExponent
  rw [←he.tsum_eq]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans ?_
  refine (he.summable.norm.tsum_le_tsum ?_ (h₃.1.mul_left (exp 1+4))).trans ?_
  · intro z
    simp only [Complex.ofReal_mul]
    rw [show (μ z:ℂ)*wave (X z) - μ z -
      (Complex.I * (μ z * (X z:ℂ)) - (μ z * ((X z)^2:ℝ):ℂ)/2) =
        (μ z:ℂ) * (wave (X z) - 1 - normalExponent (X z) ((X z)^2)) by
          unfold normalExponent; ring]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.pos _),mul_left_comm _ (μ z)]
    exact mul_le_mul_of_nonneg_left (cubic_wave_bound _) (hw.pos _)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h₃.2 (by positivity)

theorem Weight.wave_gauss (hw : Weight μ) (hm : HasSum μ 1)
    (h₁ : HasSum (fun z ↦ μ z * X z) a)
    (h₂ : HasSum (fun z ↦ μ z * (X z)^2) b)
    (h₃ : Moment μ (fun z ↦ |X z|^3) c) (hd : 0 ≤ d) :
    ‖charValue μ X - Complex.exp (normalExponent a d)‖ ≤
      (exp 1 + 4) * c + |b-d|/2 + 3*(|a|+|d|/2)^2 := by
  have he : ‖normalExponent a b - normalExponent a d‖ = |b-d|/2 := by
    rw [show normalExponent a b - normalExponent a d = -((↑(b-d):ℂ)/2)
      by unfold normalExponent; push_cast; ring]
    simp only [norm_neg,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  rw [show charValue μ X - Complex.exp (normalExponent a d) =
      (charValue μ X - 1 - normalExponent a b) + (normalExponent a b - normalExponent a d) -
        (Complex.exp (normalExponent a d) - 1 - normalExponent a d) by ring]
  exact (norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (hw.wave_second hm h₁ h₂ h₃) he.le))
      (normal_error a hd))

end Matching

end
end
end PolynomialVisits
