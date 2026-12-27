module

public import PolynomialVisits.ShortModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A telescoping majorant for the minimum of the two covariance estimates -/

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

def cap (R : ℝ) (i : ℕ) := R*√i / (R+√i)

theorem cap_le (hr : 0 < R) (i : ℕ) : cap R i ≤ R := by
  rw [cap,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg R]

theorem cap_step (hr : 0 < R) (i : ℕ) :
    (cap R (i+1)-cap R i)*((√(i+1:ℝ)+√i)*(R+√(i+1:ℝ))*(R+√i)) = R^2 := by
  rw [cap,cap,Nat.cast_succ]
  field_simp
  nlinarith only [congrArg (fun z : ℝ ↦ R^2*z) (sq_sqrt (by positivity : 0 ≤ (i:ℝ)+1)),
    congrArg (fun z : ℝ ↦ R^2*z) (sq_sqrt (Nat.cast_nonneg (α := ℝ) i))]

theorem cap_factor (hr : 0 < R) (i : ℕ) :
    (√(i+1:ℝ)+√i)*(R+√(i+1:ℝ))*(R+√i) ≤
      4*(R^2+((i:ℝ)+1))*√(i+1:ℝ) := by
  have hh : √i ≤ √(i+1:ℝ) := sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
  have he : (R+√(i+1:ℝ))^2 ≤ 2*(R^2+((i:ℝ)+1)) := by
    nlinarith [sq_nonneg (R-√(i+1:ℝ)),sq_sqrt (by positivity : 0 ≤ (i:ℝ)+1)]
  rw [mul_assoc]
  refine le_trans (mul_le_mul (b := 2*√(i+1:ℝ)) (d := 2*(R^2+((i:ℝ)+1))) (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hh R) (by positivity)) ?_)
    (by positivity) (by positivity)) ?_
  · rw [←sq];exact he
  exact le_of_eq (by ring)

theorem cap_charge {x : ℝ} (hr : 0 < R) (hx : 0 ≤ x) (h₁ : √(i+1:ℝ)*x ≤ C)
    (h₂ : ((i:ℝ)+1)*(√(i+1:ℝ)*x) ≤ C*R^2) :
    x ≤ 8*C*(cap R (i+1)-cap R i) := by
  apply le_of_mul_le_mul_right _ (by positivity :
    0 < (√(i+1:ℝ)+√i)*(R+√(i+1:ℝ))*(R+√i))
  rw [mul_assoc (8*C),cap_step hr]
  refine (mul_le_mul_of_nonneg_left (cap_factor hr i) hx).trans ?_
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg R)]

theorem capped_triangle {R : ℝ} (hr : 0 < R) (f : ℕ → ℕ → ℝ) (ha : 0 ≤ A)
    (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, i < n → f i i ≤ C)
    (hp : ∀ i j, i < j → j < n → f i j ≤ A * (cap R (j-i) - cap R (j-i-1))) :
    ∑ i ∈ range n, ∑ j ∈ range n, f i j ≤ n * (C + 2*A*R) := by
  suffices hh : ∀ k : ℕ, k ≤ n →
      ∑ i ∈ range k, ∑ j ∈ range k, f i j ≤ k * (C + 2*A*R) from hh n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := ih (by omega)
    simp only [sum_range_succ,sum_add_distrib]
    have hb : ∑ i ∈ range k, f i k ≤ A*R := by
      refine (sum_le_sum (fun i hi ↦ hp i k (mem_range.mp hi) hk)).trans ?_
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ ha
      rw [←sum_range_reflect]
      have he : ∑ i ∈ range k, (cap R (k-(k-1-i)) - cap R (k-(k-1-i)-1)) =
          ∑ i ∈ range k, (cap R (i+1)-cap R i) := by
        refine sum_congr rfl fun i hi ↦ ?_
        have h := mem_range.mp hi
        rw [show k-(k-1-i) = i+1 by omega,Nat.add_sub_cancel]
      rw [he,sum_range_sub,show cap R 0 = 0 by simp [cap],sub_zero]
      exact cap_le hr k
    rw [show (∑ j ∈ range k, f k j) = ∑ j ∈ range k, f j k from
      sum_congr rfl (fun j _ ↦ hs k j),Nat.cast_succ]
    linarith [hd k hk]

end Short

end
end
end PolynomialVisits
