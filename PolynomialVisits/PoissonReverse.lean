module

public import PolynomialVisits.PoissonQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Exact quadratic remainder with the new law in the denominator -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t u : ι → ℝ≥0} {f g : (ι → ℕ) → ℝ} {a b : ℝ}

def tiltRate (t u : ι → ℝ≥0) (i : ι) := t i ^ 2 / u i

def linearized (t u : ι → ℝ≥0) (x : ι → ℕ) := 1 + tangent t (displacementRate t u) x

def reverseCost (t u : ι → ℝ≥0) := sharpCost u (displacementRate t u)

theorem reverseCost_eq (t u : ι → ℝ≥0) :
    reverseCost t u = sharpCost u (displacementRate u t) :=
  sum_congr rfl fun _ _ ↦ by simp only [displacementRate, sub_sq_comm]

namespace GridMean

theorem affine (ht : ∀ i, 0 < (t i:ℝ)) (u : ι → ℝ≥0) :
    GridMean t (linearized t u) 1 :=
  ((const t 1).add (centered ht _)).congr (fun _ ↦ rfl) (add_zero 1).symm

theorem tilted (ht : ∀ i, 0 < (t i:ℝ)) (hu : ∀ i, 0 < (u i:ℝ)) :
    GridMean (tiltRate t u) (linearized t u) (1 - reverseCost t u) := by
  refine ((const _ 1).add (linear t (tiltRate t u) (displacementRate t u))).congr
    (fun _ ↦ rfl) ?_
  unfold reverseCost sharpCost
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have := ht i
  have := hu i
  simp only [tiltRate, NNReal.coe_div, NNReal.coe_pow, displacementRate]
  field_simp
  ring

theorem affine_square (ht : ∀ i, 0 < (t i:ℝ)) (hu : ∀ i, 0 < (u i:ℝ)) :
    GridMean (tiltRate t u) (fun x ↦ linearized t u x ^ 2)
      (1 - reverseCost t u + reverseCost t u ^ 2) := by
  classical
  let w := displacementRate t u
  let v := tiltRate t u
  let F := linearized t u
  let a := 1 - reverseCost t u
  have h : GridMean v F a := tilted ht hu
  have hu' (i : ι) : GridMean v (fun x ↦ x i * F x) (v i * (a + w i/t i)) := by
    refine size_bias i ((h.add (const v (w i/t i))).congr (fun x ↦ ?_) rfl)
    simp only [F, linearized, tangent_bump, add_assoc, w]
  let G (i : ι) (x : ι → ℕ) := w i * ((x i:ℝ)/t i-1) * F x
  have hG (i : ι) : GridMean v (G i) ((w i ^ 2 / u i) * (1-a)) := by
    refine (mul (w i) (sub (mul (t i:ℝ)⁻¹ (hu' i)) h)).congr ?_ ?_
    · intro x
      unfold G
      ring
    · have hp := ht i
      have hq := hu i
      simp only [v, w, tiltRate, NNReal.coe_div, NNReal.coe_pow, displacementRate]
      field_simp
      ring
  refine (h.add (sum (s := univ) (F := G) (fun i _ ↦ hG i))).congr ?_ ?_
  · intro x
    simp only [G, ← sum_mul]
    change F x ^ 2 = F x + tangent t w x * F x
    rw [sq, ← one_add_mul]
    rfl
  · rw [← sum_mul]
    change _ = a + reverseCost t u * (1 - a)
    unfold a
    ring

end GridMean

theorem squared_weight (hu : ∀ i, 0 < (u i:ℝ)) (t : ι → ℝ≥0) (x : ι → ℕ) :
    poissonWeight t x ^ 2 =
      poissonWeight u x * (exp (reverseCost t u) * poissonWeight (tiltRate t u) x) := by
  rw [reverseCost_eq]
  simp only [poissonWeight, sharpCost, displacementRate, tiltRate, NNReal.coe_div, NNReal.coe_pow,
    exp_sum, ← prod_pow, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ squared_mass (hu i) _ _

/-- An alternative to the off-box argument in §7. Both denominators give
quadratic decay in the dimensionless shift cost. -/
theorem reverse_chi_sq (ht : ∀ i, 0 < (t i:ℝ)) (hu : ∀ i, 0 < (u i:ℝ)) :
    HasSum (fun x ↦ tangentError t u x ^ 2 / poissonWeight u x)
      (exp (reverseCost t u) * (1 - reverseCost t u + reverseCost t u ^ 2) - 1) := by
  have hh := HasSum.mul_left (exp (reverseCost t u)) (GridMean.affine_square ht hu)
  have hc := (hh.sub (HasSum.mul_left 2 (GridMean.affine ht u))).add (poissonWeight_hasSum u)
  rw [show (2:ℝ) * 1 = 2 by norm_num, sub_add, show (2:ℝ) - 1 = 1 by norm_num] at hc
  refine hc.congr_fun fun x ↦ ?_
  have hq := poissonWeight_pos hu x
  rw [div_eq_iff hq.ne']
  change tangentError t u x ^ 2 = (exp _ * (poissonWeight _ x * linearized t u x ^ 2) -
    2 * (poissonWeight t x * linearized t u x) + poissonWeight u x) * poissonWeight u x
  have he : tangentError t u x = poissonWeight u x - poissonWeight t x * linearized t u x := by
    unfold tangentError linearized
    ring
  rw [he, sub_sq, mul_pow, squared_weight hu t x]
  ring

theorem reverse_bound (x : ℝ) :
    exp x * (1 - x + x ^ 2) - 1 ≤ exp x * x ^ 2 := by
  have hc := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, add_neg_cancel, exp_zero] at hc
  linarith

end
end
end PolynomialVisits
