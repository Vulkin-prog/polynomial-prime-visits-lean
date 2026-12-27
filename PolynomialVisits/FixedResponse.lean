module

public import PolynomialVisits.DoubleDifference
public import PolynomialVisits.StepPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # No harmonic loss for the mean square at a fixed shift -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

variable {d : ℕ → ℝ}
variable (D : Regular μ X T m C n) (hd : ∀ i, i < n → |d i| ≤ 2)
include D hd

theorem Regular.fixed_energy (k : ℕ → ℤ) (hr : 1 ≤ R) (hw : |(w:ℝ)| ≤ R) :
    √T * (∫ z, response X k w d n z ^ 2 ∂μ) ≤
      264 * C^2 * n * R := by
  rw [response_square]
  have hc := D.nonneg
  have hp := zero_lt_one.trans_le hr
  have he : n*(8*C+2*(4*(8*(4*C^2)))*R) ≤ 264*C^2*n*R := by
    have hh := mul_le_mul_of_nonneg_right (show C ≤ C^2 * R by
      exact (le_self_pow₀ D.cost (by decide : (2:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_right (sq_nonneg _) hr)) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  refine le_trans (capped_triangle hp _ (by positivity) ?_ ?_ ?_) he
  · intro i j
    rw [entry,entry,mul_comm (d i)]
    simp_rw [mul_comm (diff X k w i _)]
  · intro i hi
    rw [entry]
    refine (mul_le_mul_of_nonneg_left (D.diag hi k w) (mul_self_nonneg _)).trans ?_
    rw [←sq,←sq_abs (d i)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i hi) 2)
      (by positivity)).trans_eq (by ring)
  intro i j hij hj
  rw [entry]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg T),mul_assoc 4]
  have ha := mul_le_mul (hd i (hij.trans hj)) (hd j hj) (abs_nonneg _) (by norm_num)
  rw [show (2:ℝ)*2 = 4 by norm_num] at ha
  refine mul_le_mul ha ?_ (by positivity) (by norm_num)
  let a := j-i-1
  have hh : j-i = a+1 := by unfold a;omega
  have hu : (a:ℝ)+1 = (j:ℝ)-i := by rw [←Nat.cast_succ, Nat.succ_eq_add_one,←hh,Nat.cast_sub hij.le]
  rw [show cap R (j-i) = cap R (a+1) by rw [hh]]
  refine cap_charge hp (by positivity) ?_ ?_
  · rw [hu]
    exact D.rough hij hj k w
  rw [hu]
  exact (D.fine hij hj k w).trans (mul_le_mul (by nlinarith [sq_nonneg C])
    (pow_le_pow_left₀ (abs_nonneg _) hw 2) (sq_nonneg _) (by positivity))

end Short

end
end
end PolynomialVisits
