module

public import PolynomialVisits.DisplacementError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing errors from both ends of a translated time grid -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {c t x y L M α : ℝ} {S : Finset ℕ} {n : ℕ}

def expSeries (c : ℝ) := (1 - exp (-c))⁻¹

theorem expSeries_bound (S : Finset ℕ) (hc : 0 < c) :
    ∑ j ∈ S, exp (-(c*j)) ≤ expSeries c := by
  have hh : exp (-c) < 1 := exp_lt_one_iff.mpr (by linarith)
  unfold expSeries
  rw [← tsum_geometric_of_lt_one (exp_pos _).le hh]
  refine ((sum_congr rfl fun (j : ℕ) (_ : j ∈ S) ↦
    show exp (-(c*j)) = exp (-c)^j by rw [←exp_natCast_mul]; congr 1;ring).le).trans ?_
  exact (summable_geometric_of_lt_one (exp_pos _).le hh).sum_le_tsum S (fun _ _ ↦ by positivity)

theorem reversed_exp_bound (h : ∀ j ∈ S, j ≤ n) (hc : 0 < c) :
    ∑ j ∈ S, exp (-(c*((n-j:ℕ):ℝ))) ≤ expSeries c := by
  have hi : Set.InjOn (fun j ↦ n-j) ↑S := by
    intro i hi j hj he
    have := h i hi
    have := h j hj
    dsimp at he
    omega
  have hn := expSeries_bound (S.image (fun j ↦ n-j)) hc
  rwa [sum_image hi] at hn

theorem sum_from_ends (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    {f : ℕ → ℝ} (h : ∀ j ∈ S, j ≤ n)
    (hf : ∀ j ∈ S, f j ≤ x * exp (-(c*(j:ℝ))) + y * exp (-(1/6*((n-j:ℕ):ℝ)))) :
    ∑ j ∈ S, f j ≤ x * expSeries c + y * expSeries (1/6) := by
  refine (sum_le_sum hf).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (expSeries_bound S hc) hx)
    (mul_le_mul_of_nonneg_left (reversed_exp_bound h (by norm_num)) hy)

theorem cut_lower (hz : 3/2 ≤ cutAt (exp L) M) :
    1/3*exp M ≤ L := by
  have h₀ : log (3/2) ≤ L/exp M :=
    (log_le_log (by norm_num) hz).trans_eq (log_cut L M)
  have h₁ := one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/2 by norm_num)
  norm_num at h₁
  exact (le_div_iff₀ (exp_pos _)).mp (h₁.trans h₀)

theorem log_cut_lower (hz : 3/2 ≤ cutAt (exp L) M) :
    (M-t)/3 ≤ log (cutAt (exp L) t) := by
  rw [log_cut]
  have hw : M - t ≤ exp (M-t) := by linarith [add_one_le_exp (M-t)]
  refine (div_le_div_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [exp_sub,div_right_comm,div_eq_inv_mul (exp M)]
  exact div_le_div_of_nonneg_right (by simpa only [one_div] using cut_lower hz) (exp_pos _).le

theorem sqrt_subadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x+y) ≤ √x + √y := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [add_sq,sq_sqrt hx,sq_sqrt hy]
  linarith [show 0 ≤ 2*√x*√y by positivity]

theorem sqrt_decay (hx : 0 ≤ x) {u : ℝ} (h : y ≤ exp (-(2*u))) :
    √(x*y) ≤ √x * exp (-u) := by
  rw [sqrt_mul hx]
  refine mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨(exp_pos _).le,?_⟩) (sqrt_nonneg _)
  rw [←exp_natCast_mul]
  push_cast
  rwa [show 2*(-u) = -(2*u) by ring]

theorem left_loss (hc : 0 < c) (ht : 1 ≤ t) (hx : x ≤ t) :
    normalLoss c t ≤ exp (-(2*(c/4*x))) := by
  have hw : (1:ℝ)/2 ≤ log (2+t) := by
    refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2+t))
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    exact this
  have he : x ≤ t^2 := by nlinarith
  apply exp_le_exp.mpr
  rw [show 2*(c/4*x) = c*x*(1/2) by ring]
  exact neg_le_neg (mul_le_mul (mul_le_mul_of_nonneg_left he hc.le) hw
    (by norm_num) (by positivity))

theorem inverse_scale (hz : 3/2 ≤ cutAt (exp L) M) (hx : x ≤ M) :
    1/L ≤ 3 * exp (-(2*(1/2*x))) := by
  have hu := (show 0 < 1/3*exp M by positivity).trans_le (cut_lower hz)
  rw [show 2*(1/2*x) = x by ring,exp_neg,←div_eq_mul_inv]
  rw [div_le_div_iff₀ hu (exp_pos x)]
  linarith [cut_lower hz,exp_le_exp.mpr hx]

theorem inverse_cut (hz : 3/2 ≤ cutAt (exp L) M) (hx : x ≤ M-t) :
    1/cutAt (exp L) t ≤ exp (-(2*(1/6*x))) := by
  rw [one_div,show (cutAt (exp L) t)⁻¹ = exp (-log (cutAt (exp L) t)) by
    rw [exp_neg,exp_log (show 0 < cutAt (exp L) t by unfold cutAt; positivity)]]
  exact exp_le_exp.mpr (by linarith [log_cut_lower (t := t) hz])

end
end
end PolynomialVisits.Valuations
