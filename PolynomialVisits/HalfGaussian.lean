module

public import PolynomialVisits.FourierMethod
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The absolute Gaussian law at the original arithmetic normalization -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {μ : Measure ℝ} {q n : ℕ} {u t v B : ℝ}

open ProbabilityTheory
open scoped NNReal

def folded (r : ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ) (fun x ↦ |x|/r)

theorem folded_eq (r : ℝ) :
    (folded r : Measure ℝ) = (gaussianReal 0 1).map (fun x ↦ |x|/r) := rfl

theorem folded_positive {r : ℝ} (hr : 0 < r) : Positive (folded r) := by
  rw [Positive,folded_eq,ae_map_iff (p := fun y : ℝ ↦ 0 ≤ y)
    (by fun_prop) measurableSet_Ici]
  exact Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) hr.le

theorem folded_finite (r : ℝ) : FinitePowers (folded r) := by
  intro q
  rw [folded_eq,integrable_map_measure (by fun_prop) (by fun_prop)]
  by_cases h : q = 0
  · subst q
    simp [Function.comp_def]
  have hi := (memLp_id_gaussianReal' (μ := 0) (v := 1) q (by simp)).integrable_norm_pow h
  simpa only [Function.comp_def,Real.norm_eq_abs,id,div_pow] using hi.div_const (r^q)

theorem square_integral (q : ℕ) :
    (∫ x : ℝ, |x|^q * exp (-(1/2:ℝ) * |x|^2)) =
      (√2)^(q+1) * Gamma (((q:ℝ)+1)/2) := by
  have he := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (q:ℝ)) (b := 1/2)
    (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) q)]) (by norm_num)
  simp only [rpow_natCast,rpow_two] at he
  have hh : (1/2:ℝ) ^ (-((q:ℝ)+1)/2) = √2 ^ (q+1) := by
    rw [neg_div,Real.rpow_neg (by norm_num),one_div (2:ℝ),Real.inv_rpow (by norm_num),
      inv_inv,sqrt_eq_rpow,← rpow_mul_natCast (by norm_num),Nat.cast_succ]
    congr 1
    ring
  rw [integral_comp_abs (f := fun x ↦ x^q * exp (-(1/2:ℝ) * x^2)),he,hh]
  ring

theorem folded_moment (r : ℝ) (q : ℕ) :
    power (folded r) q = (√2)^q * Gamma (((q:ℝ)+1)/2) / (√π * r^q) := by
  rw [power,folded_eq,
    integral_map (by fun_prop) (by fun_prop),integral_gaussianReal_eq_integral_smul one_ne_zero]
  let a := (√(2*π))⁻¹ / r^q
  have he (x : ℝ) :
      gaussianPDFReal 0 1 x • (|x|/r)^q = a * (|x|^q * exp (-(1/2:ℝ) * |x|^2)) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,sq_abs,smul_eq_mul,a,
      div_pow,show -x^2/2 = -(1/2:ℝ)*x^2 by ring]
    ring
  simp_rw [he]
  rw [integral_const_mul,square_integral]
  dsimp only [a]
  rw [pow_succ,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hp : (√2:ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv,mul_inv]
  ring_nf
  field_simp

theorem gamma_double (q : ℕ) :
    Gamma (((q:ℝ)+1)/2) * Gamma ((q:ℝ)/2+1) =
      (q.factorial:ℝ) * ((2:ℝ)^q)⁻¹ * √π := by
  have he := Gamma_mul_Gamma_add_half_of_pos (show (0:ℝ) < ((q:ℝ)+1)/2 by positivity)
  rw [show ((q:ℝ)+1)/2+1/2 = q/2+1 by ring,mul_div_cancel₀ _ (by norm_num),
    Gamma_nat_eq_factorial,show 1-((q:ℝ)+1) = -(q:ℝ) by ring,
    Real.rpow_neg (by norm_num),rpow_natCast] at he
  exact he

theorem folded_formula {r : ℝ} (hr : 0 < r) (q : ℕ) :
    power (folded r) q = mainMoment 1 (1 / (√(2*π)*r)) q := by
  have hp := Gamma_pos_of_pos (show 0 < (q:ℝ)/2+1 by positivity)
  have he : (√2)^q * (√2)^q = (2:ℝ)^q := by
    rw [← mul_pow,mul_self_sqrt (by norm_num)]
  rw [folded_moment,mainMoment,content,ite_eq_left rfl,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2),div_pow,mul_pow,mul_pow,one_pow]
  have hg := gamma_double q
  field_simp
  field_simp at hg
  rw [← he] at hg
  linear_combination hg

theorem content_bound {d : ℕ} (hd : d = 1 ∨ d = 2) (q : ℕ) :
    content d q ≤ (content d 1)^q := by
  refine le_of_tendsto_of_tendsto (simplex_mass hd q) ((mass_asymptotic hd).pow q) ?_
  filter_upwards [eventually_gt_atTop 0] with T ht
  simp only [div_pow,visitMass_eq]
  have he := simplex_majorant q T
    (fun g i ↦ 1 / atomScale d (g i)) (fun j ↦ 1 / atomScale d j)
    (fun _ _ ↦ div_nonneg zero_le_one (atomScale_nonneg ..))
    (fun _ _ _ ↦ ⟨div_nonneg zero_le_one (atomScale_nonneg ..),le_rfl⟩)
  exact div_le_div_of_nonneg_right he (pow_nonneg (duration_pos d ht).le _)

theorem main_bound {d : ℕ} (hd : d = 1 ∨ d = 2) {a : ℝ} (ha : 0 < a) (q : ℕ) :
    mainMoment d a q ≤ q.factorial * (content d 1 * a)^q := by
  rw [mainMoment,mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (content_bound hd q) (by positivity)) (by positivity)

end Occupation

end
end
end PolynomialVisits
