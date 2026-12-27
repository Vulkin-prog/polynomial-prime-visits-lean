module

public import PolynomialVisits.ShortModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Off-diagonal cancellation for two displaced lattice hits -/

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

def pulse (Y : Ω → ℤ) (k : ℤ) (z : Ω) : ℝ := if Y z = k then 1 else 0

def diff (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (w : ℤ) (i : ℕ) (z : Ω) :=
  pulse (X i) (k i+w) z - pulse (X i) (k i) z

variable {U V : Ω → ℤ} {x y : ℤ}

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem pulse_bounds (U : Ω → ℤ) (x : ℤ) (z : Ω) :
    0 ≤ pulse U x z ∧ pulse U x z ≤ 1 := by unfold pulse;split <;> simp

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem diff_bound (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (w : ℤ) (i : ℕ) (z : Ω) :
    |diff X k w i z| ≤ 1 := by
  unfold diff
  rw [abs_le]
  constructor <;> linarith [pulse_bounds (X i) (k i+w) z,pulse_bounds (X i) (k i) z]

theorem bounded {f : Ω → ℝ} {a : ℝ} (h : ∀ z, |f z| ≤ a) : Integrable f μ :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable a
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact h z)

theorem pulse_int (U : Ω → ℤ) (x : ℤ) : Integrable (pulse U x) μ :=
  bounded fun z ↦ (abs_of_nonneg (pulse_bounds U x z).1).trans_le (pulse_bounds U x z).2

theorem pulse_pair (U V : Ω → ℤ) (x y : ℤ) :
    Integrable (fun z ↦ pulse U x z * pulse V y z) μ :=
  bounded (a := 1) fun z ↦ by unfold pulse;split_ifs <;> norm_num

omit [IsProbabilityMeasure μ] in
theorem pulse_mass (U : Ω → ℤ) (x : ℤ) :
    (∫ z, pulse U x z ∂μ) = hitProb μ U x :=
  by
    rw [hitProb,← integral_indicator_one (Set.to_countable {z | U z = x}).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [Set.indicator,pulse]

omit [IsProbabilityMeasure μ] in
theorem pulse_joint (U V : Ω → ℤ) (x y : ℤ) :
    (∫ z, pulse U x z * pulse V y z ∂μ) = jointHit μ U V x y := by
  rw [jointHit,←integral_indicator_one (Set.to_countable {z | U z = x ∧ V z = y}).measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [pulse,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply]
  split_ifs <;> simp_all

variable (D : Model μ X T m C n)
include D

theorem Model.mixed (hi : i < j) (hj : j < n) (k : ℕ → ℤ) (x w : ℤ) :
    √T * |∫ z, pulse (X i) x z * diff X k w j z ∂μ| ≤ C^2 * |(w:ℝ)| / (j-i:ℝ) := by
  simp only [diff,mul_sub]
  rw [integral_sub (pulse_pair ..) (pulse_pair ..),pulse_joint,pulse_joint,
    hit_joint (D.pair hi hj),hit_joint (D.pair hi hj),←mul_sub,abs_mul,
    abs_of_nonneg (hit_nonneg ..),←mul_assoc]
  have hs := D.smooth i j hi hj (k j+w-x) (k j-x)
  rw [Int.cast_sub,Int.cast_add,Int.cast_sub,
    show (k j:ℝ)+w-x-(k j-x) = w by ring] at hs
  have ht : 0 < (j:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hi)
  rw [le_div_iff₀ ht, mul_assoc,mul_comm _ ((j:ℝ)-i)]
  rw [show C^2 * |(w:ℝ)| = C * (C * |(w:ℝ)|) by ring]
  exact mul_le_mul (D.peak i (hi.trans hj) x) hs (by positivity) D.nonneg

omit D in
theorem pulse_diff (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (w x : ℤ) (i j : ℕ) :
    Integrable (fun z ↦ pulse (X i) x z * diff X k w j z) μ := by
  simp only [diff,mul_sub]
  exact (pulse_pair ..).sub (pulse_pair ..)

omit D in
theorem diff_diff (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (w : ℤ) (i j : ℕ) :
    Integrable (fun z ↦ diff X k w i z * diff X k w j z) μ :=
  bounded (a := 1) fun z ↦ by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (diff_bound ..)).trans (diff_bound ..)

theorem Model.off_diag (hi : i < j) (hj : j < n) (k : ℕ → ℤ) (w : ℤ) :
    √T * |∫ z, diff X k w i z * diff X k w j z ∂μ| ≤
      2 * C^2 * |(w:ℝ)| / (j-i:ℝ) := by
  have he (z) : diff X k w i z = pulse (X i) (k i+w) z - pulse (X i) (k i) z := rfl
  simp only [he,sub_mul]
  rw [integral_sub (pulse_diff ..) (pulse_diff ..)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sqrt_nonneg T)).trans ?_
  rw [mul_add]
  exact (add_le_add (D.mixed hi hj k (k i+w) w) (D.mixed hi hj k (k i) w)).trans_eq (by ring)

theorem Model.diag (hi : i < n) (k : ℕ → ℤ) (w : ℤ) :
    √T * (∫ z, diff X k w i z * diff X k w i z ∂μ) ≤ 2*C := by
  have hh (z) : diff X k w i z * diff X k w i z ≤ pulse (X i) (k i+w) z + pulse (X i) (k i) z := by
    unfold diff pulse;split_ifs <;> norm_num
  have ha := integral_mono (diff_diff (μ := μ) ..)
    ((pulse_int ..).add (pulse_int ..)) hh
  refine (mul_le_mul_of_nonneg_left ha (sqrt_nonneg T)).trans ?_
  simp only [Pi.add_apply,integral_add (pulse_int ..) (pulse_int ..),pulse_mass,mul_add]
  linarith [D.peak i hi (k i+w),D.peak i hi (k i)]

end Short

end
end
end PolynomialVisits
