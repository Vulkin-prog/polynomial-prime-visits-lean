module

public import PolynomialVisits.ResponseEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancellation of both signs in the covariance of two lattice differences -/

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

structure Regular (μ : Measure Ω) (X : ℕ → Ω → ℤ) (T m C : ℝ) (n : ℕ) : Prop
    extends Model μ X T m C n where
  level : ∀ i, i < n → ∀ k l : ℤ,
    T * |hitProb μ (X i) k - hitProb μ (X i) l| ≤ C * |(k:ℝ)-l|
  atom : ∀ i j, i < j → j < n → ∀ k, √((j:ℝ)-i) * hitProb μ (X j-X i) k ≤ C
  second : ∀ i j, i < j → j < n → ∀ k h : ℤ,
    let p := hitProb μ (X j-X i)
    ((j:ℝ)-i) * (√((j:ℝ)-i) * |p k - p (k-h) - (p (k+h) - p k)|) ≤ C * |(h:ℝ)|^2

variable (D : Regular μ X T m C n)
include D

theorem Regular.ident (hi : i < j) (hj : j < n) (k : ℕ → ℤ) (w : ℤ) :
    let a := hitProb μ (X i)
    let p := hitProb μ (X j-X i)
    let x := k j - k i
    (∫ z, diff X k w i z * diff X k w j z ∂μ) =
      a (k i+w) * (p x - p (x-w)) - a (k i) * (p (x+w) - p x) := by
  intro a p x
  have he (z) : diff X k w i z = pulse (X i) (k i+w) z - pulse (X i) (k i) z := rfl
  simp only [he,sub_mul]
  rw [integral_sub (pulse_diff ..) (pulse_diff ..)]
  simp only [diff,mul_sub]
  rw [integral_sub (pulse_pair ..) (pulse_pair ..),integral_sub (pulse_pair ..) (pulse_pair ..)]
  simp only [pulse_joint,
    hit_joint (D.pair hi hj),←mul_sub,add_sub_add_right_eq_sub,
    show k j - (k i+w) = x-w by unfold x;omega,show k j+w-k i = x+w by unfold x;omega]
  rfl

omit [IsProbabilityMeasure μ] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem Regular.gap (_hi : i < j) (hj : j < n) : √((j:ℝ)-i) ≤ √T := by
  apply sqrt_le_sqrt
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans ((Nat.cast_le.mpr hj.le).trans D.base)

theorem Regular.rough (hi : i < j) (hj : j < n) (k : ℕ → ℤ) (w : ℤ) :
    √((j:ℝ)-i) * (√T * |∫ z, diff X k w i z * diff X k w j z ∂μ|) ≤ 4*C^2 := by
  let a := hitProb μ (X i)
  let p := hitProb μ (X j-X i)
  have he (x y b : ℤ) : √((j:ℝ)-i) * (√T * |a b * (p x - p y)|) ≤ C*(C+C) := by
    have hh : √((j:ℝ)-i) * |p x - p y| ≤ C+C := by
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sqrt_nonneg _)).trans ?_
      rw [abs_of_nonneg (hit_nonneg _ _ _),abs_of_nonneg (hit_nonneg _ _ _),mul_add]
      exact add_le_add (D.atom i j hi hj x) (D.atom i j hi hj y)
    rw [abs_mul,abs_of_nonneg (hit_nonneg ..),←mul_assoc (√T),mul_left_comm (√((j:ℝ)-i))]
    exact mul_le_mul (D.peak i (hi.trans hj) b) hh (by positivity) D.nonneg
  rw [D.ident hi hj]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (abs_sub _ _) (sqrt_nonneg _)) (sqrt_nonneg _)).trans ?_
  rw [mul_add,mul_add]
  exact (add_le_add (he ..) (he ..)).trans_eq (by ring)

theorem Regular.fine (hi : i < j) (hj : j < n) (k : ℕ → ℤ) (w : ℤ) :
    ((j:ℝ)-i) * (√((j:ℝ)-i) * (√T * |∫ z, diff X k w i z * diff X k w j z ∂μ|)) ≤
      2*C^2 * |(w:ℝ)|^2 := by
  let a := hitProb μ (X i)
  let p := hitProb μ (X j-X i)
  let x := k j - k i
  let r := (j:ℝ)-i
  have hc := D.nonneg
  have hr : 0 < r := sub_pos.mpr (Nat.cast_lt.mpr hi)
  have he : a (k i+w) * (p x - p (x-w)) - a (k i) * (p (x+w) - p x) =
      (a (k i+w)-a (k i)) * (p x-p (x-w)) +
        a (k i) * (p x-p (x-w)-(p (x+w)-p x)) := by ring
  have hf : r * (√r * (√T * |(a (k i+w)-a (k i)) * (p x-p (x-w))|)) ≤
      C^2 * |(w:ℝ)|^2 := by
    have hh := D.level i (hi.trans hj) (k i+w) (k i)
    rw [Int.cast_add,add_sub_cancel_left] at hh
    have hg := D.smooth i j hi hj x (x-w)
    rw [Int.cast_sub x w,sub_sub_cancel] at hg
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (D.gap hi hj) (by positivity)) hr.le).trans ?_
    rw [abs_mul,←mul_assoc (√T),mul_self_sqrt D.positive.le]
    refine le_trans (le_of_eq ?_) ((mul_le_mul hh hg (by positivity) (by positivity)).trans_eq
      (by ring))
    unfold r a p
    ring
  have hs : r * (√r * (√T * |a (k i) * (p x-p (x-w)-(p (x+w)-p x))|)) ≤
      C^2 * |(w:ℝ)|^2 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ a (k i) from hit_nonneg ..)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul (D.peak i (hi.trans hj) (k i))
      (D.second i j hi hj x w) (by positivity) D.nonneg).trans_eq (by ring))
    unfold r a p
    ring
  rw [D.ident hi hj,he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_add_le ..) (sqrt_nonneg T)) (sqrt_nonneg _)) hr.le).trans ?_
  rw [mul_add,mul_add,mul_add]
  exact (add_le_add hf hs).trans_eq (by ring)

end Short

end
end
end PolynomialVisits
