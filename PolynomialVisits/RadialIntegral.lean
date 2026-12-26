module

public import PolynomialVisits.GaussianProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian domination for moments of the sup norm on product spaces -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {c x : ℝ} {κ : Type*} [Fintype κ]

theorem gaussian_sup_integrable (κ : Type*) [Fintype κ] (hc : 0 < c) :
    Integrable (fun x : κ → ℝ ↦ exp (-(c * ‖x‖^2))) := by
  let d : ℝ := Fintype.card κ
  let q := c / (d+1)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hq : 0 < q := by unfold q; positivity
  have hh : Integrable (fun x : κ → ℝ ↦ ∏ i, exp (-q * x i ^ 2)) :=
    Integrable.fintype_prod (f := fun _ x ↦ exp (-q * x ^ 2)) (fun _ ↦ integrable_exp_neg_mul_sq hq)
  refine hh.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le,← Real.exp_sum,exp_le_exp,← mul_sum,neg_mul,neg_le_neg_iff]
  have hu : ∑ i, (x i)^2 ≤ d * ‖x‖^2 := by
    have hh := sum_le_sum (s := univ) (fun i _ ↦ pow_le_pow_left₀
      (norm_nonneg _) (norm_le_pi_norm x i) 2)
    simpa [Real.norm_eq_abs,d] using hh
  refine (mul_le_mul_of_nonneg_left hu hq.le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show q = c/(d+1) from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem poly_exp (hc : 0 < c) (x : ℝ) :
    x ≤ (1+c⁻¹) * exp (c*x^2) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*x^2))
    (by positivity : 0 ≤ 1+c⁻¹)
  refine le_trans ?_ h
  have he : (1+c⁻¹) * (c*x^2+1) = c*x^2+1+x^2+c⁻¹ := by field_simp; ring
  rw [he]
  nlinarith [mul_nonneg hc.le (sq_nonneg x),sq_nonneg (x-1),inv_pos.mpr hc]

theorem sup_moment (κ : Type*) [Fintype κ] (hc : 0 < c) (n : ℕ) :
    Integrable (fun x : κ → ℝ ↦ ‖x‖^n * exp (-(c * ‖x‖^2))) := by
  let a := c / (n+1)
  have ha : 0 < a := by unfold a; positivity
  have he : (n:ℝ)*a + a = c := by rw [← add_one_mul]; exact mul_div_cancel₀ _ (by positivity)
  have hh := (gaussian_sup_integrable κ ha).const_mul ((1+a⁻¹)^n)
  refine hh.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) (poly_exp ha ‖x‖) n)
    (exp_pos _).le).trans_eq ?_
  rw [mul_pow,← exp_natCast_mul,mul_assoc,← exp_add]
  congr 2
  rw [← he]
  ring

end
end
end PolynomialVisits
