module

public import PolynomialVisits.TiltedModel
public import PolynomialVisits.AbsorbPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing all polynomial and linear exponential factors in the discrepancy tail -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {D x y : ℝ}

def linearCost (c D : ℝ) := exp (D * exp (2*D/c))

theorem linearCost_pos (c D : ℝ) : 0 < linearCost c D := exp_pos _

theorem linear_loss (hc : 0 < c) (hd : 0 ≤ D) (hx : 0 ≤ x) :
    exp (D*x) * loss c x ≤ linearCost c D * loss (c/2) x := by
  unfold loss linearCost
  rw [←exp_add,←exp_add,exp_le_exp]
  by_cases hh : exp (2*D/c) ≤ 2+x
  · have he := (le_log_iff_exp_le (by positivity)).mpr hh
    have hh' := (div_le_iff₀ hc).mp he
    linarith only [mul_le_mul_of_nonneg_right hh' hx, mul_nonneg hd (exp_pos (2*D/c)).le]
  have he : x ≤ exp (2*D/c) := by linarith
  have hl := log_nonneg (show 1 ≤ 2+x by linarith)
  linarith only [mul_le_mul_of_nonneg_left he hd,mul_nonneg (mul_nonneg hc.le hx) hl]

def chargeCost (d : ℕ) (c D : ℝ) :=
  linearCost c D * growthCost d (c/2)

theorem chargeCost_nonneg (hc : 0 < c) (n : ℕ) (D : ℝ) : 0 ≤ chargeCost n c D :=
  mul_nonneg (linearCost_pos ..).le (growthCost_nonneg (by positivity) _)

theorem charge_loss (hc : 0 < c) (hd : 0 ≤ D) (hy : 0 ≤ y) (hx : y ≤ x) (n : ℕ) :
    exp (D*x) * ((2*x+1)^n * loss c x) ≤
      chargeCost n c D * loss (c/4) y * exp (-(remainderRate (c/2) * x)) := by
  have hn := hy.trans hx
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (linear_loss hc hd hn)
    (show 0 ≤ (2*x+1)^n by positivity))
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (poly_loss (show 0 < c/2 by positivity) hy hx n) (linearCost_pos ..).le) ?_
  rw [show c / 2 / 2 = c / 4 by ring,chargeCost]
  exact le_of_eq (by ring)

end Valuations

end
end
end PolynomialVisits
