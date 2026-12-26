module

public import PolynomialVisits.PoissonLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The exact cost of removing degrees zero and one -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t u : ι → ℝ≥0} {f g : (ι → ℕ) → ℝ} {a b : ℝ}

theorem squared_mass {r : ℝ} (hr : 0 < r) (s : ℝ) (n : ℕ) :
    mass s n ^ 2 = mass r n * (exp ((s-r)^2/r) * mass (s^2/r) n) := by
  have he : exp (-s) ^ 2 = exp (-r) * exp ((s-r)^2/r) * exp (-(s^2/r)) := by
    rw [sq, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  have hp : (s^n)^2 = r^n * (s^2/r)^n := by
    rw [← mul_pow, mul_div_cancel₀ _ hr.ne', pow_right_comm]
  unfold mass
  rw [div_pow, mul_pow, he, hp]
  ring

theorem poissonWeight_second (ht : ∀ i, 0 < (t i:ℝ)) (u : ι → ℝ≥0) :
    HasSum (fun x ↦ poissonWeight u x ^ 2 / poissonWeight t x)
      (exp (sharpCost t (displacementRate t u))) := by
  let v (i : ι) := (u i)^2 / t i
  have hh := (poissonWeight_hasSum v).mul_left (exp (sharpCost t (displacementRate t u)))
  rw [mul_one] at hh
  refine hh.congr_fun fun x ↦ ?_
  rw [div_eq_iff (poissonWeight_pos ht x).ne', mul_comm _ (poissonWeight t x)]
  simp only [poissonWeight, sharpCost, displacementRate, v, NNReal.coe_div, NNReal.coe_pow,
    exp_sum, ← prod_pow, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ squared_mass (ht i) _ _

def tangentError (t u : ι → ℝ≥0) (x : ι → ℕ) :=
  poissonWeight u x - poissonWeight t x - poissonWeight t x * tangent t (displacementRate t u) x

/-- Equation (exactchisq) on the full nonnegative lattice. The new
parameters may vanish. Only the original means need to be positive. -/
theorem exact_chi_sq (ht : ∀ i, 0 < (t i:ℝ)) (u : ι → ℝ≥0) :
    HasSum (fun x ↦ tangentError t u x ^ 2 / poissonWeight t x)
      (exp (sharpCost t (displacementRate t u)) - 1 - sharpCost t (displacementRate t u)) := by
  let w := displacementRate t u
  have h := (poissonWeight_second ht u).sub
    (show HasSum _ (2*(1+sharpCost t w)) from
      GridMean.mul 2 ((GridMean.const u 1).add (GridMean.shifted ht u)))
  have hp := ((GridMean.const t 1).add ((GridMean.centered ht w).mul 2)).add (GridMean.square ht w)
  have he := h.add (show HasSum _ (1 + 2 * 0 + sharpCost t w) from hp)
  rw [show exp (sharpCost t w) - 2 * (1 + sharpCost t w) + (1 + 2 * 0 + sharpCost t w)
        = exp (sharpCost t w) - 1 - sharpCost t w by ring] at he
  refine he.congr_fun fun x ↦ ?_
  have hq := poissonWeight_pos ht x
  dsimp only [tangentError, w]
  field_simp
  ring

end
end
end PolynomialVisits
