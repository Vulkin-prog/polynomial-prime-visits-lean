module

public import PolynomialVisits.TwoEnds
public import PolynomialVisits.DiscrepancyTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing polynomially many levels against a superexponential tail -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {c t x y : ℝ} {S : Finset ℕ}
def remainderRate (c : ℝ) := c*log 2/4

def growthCost (n : ℕ) (c : ℝ) :=
  (2 / remainderRate c)^n * n.factorial * exp (remainderRate c)

theorem remainderRate_pos (hc : 0 < c) : 0 < remainderRate c :=
  div_pos (mul_pos hc (log_pos (by norm_num))) (by norm_num)

theorem expSeries_pos (hc : 0 < c) : 0 < expSeries c :=
  inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

theorem growthCost_nonneg (hc : 0 < c) (n : ℕ) : 0 ≤ growthCost n c := by
  have hh := remainderRate_pos hc
  unfold growthCost
  positivity

theorem poly_bound (hc : 0 < c) (hx : 0 ≤ x) (n : ℕ) :
    (2*x+1)^n ≤ growthCost n c * exp (remainderRate c * x) := by
  let r := remainderRate c
  have hr : 0 < r := remainderRate_pos hc
  have he : 2*x+1 ≤ 2/r * (r*(1+x)) := by
    rw [←mul_assoc,div_mul_cancel₀ _ hr.ne']
    linarith
  refine (pow_le_pow_left₀ (by positivity) he n).trans ?_
  rw [mul_pow]
  have ha := (div_le_iff₀ (by exact_mod_cast n.factorial_pos : (0:ℝ) < n.factorial)).mp
    (pow_div_factorial_le_exp (r*(1+x)) (by positivity) n)
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2/r)^n)).trans_eq ?_
  rw [mul_add,mul_one,exp_add]
  unfold growthCost
  dsimp only [r]
  ring

theorem poly_loss (hc : 0 < c) (hy : 0 ≤ y) (hx : y ≤ x) (n : ℕ) :
    (2*x+1)^n * loss c x ≤ growthCost n c * loss (c/2) y *
      exp (-(remainderRate c * x)) := by
  have hx' := hy.trans hx
  have hd : 2 * (remainderRate c * x) ≤ c/2*x*log (2+x) := by
    unfold remainderRate
    linarith only [mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith : 2 ≤ 2+x)) (mul_nonneg hc.le hx')]
  refine (mul_le_mul_of_nonneg_right (poly_bound hc hx' n) (show 0 ≤ loss c x from (exp_pos _).le)).trans ?_
  rw [mul_assoc (growthCost n c),mul_assoc (growthCost n c) (loss _ _)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right
    (loss_anti (by positivity : 0 ≤ c/2) hy hx) (exp_pos _).le)) (growthCost_nonneg hc n)
  rw [loss,loss,←exp_add,←exp_add,exp_le_exp]
  linarith only [hd]

end
end
end PolynomialVisits.Valuations
