module

public import PolynomialVisits.ShortModel
public import PolynomialVisits.Curvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar difference bounds for all positive integer waiting times -/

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

open Matching Valuations

structure Shape (p : ℤ → ℝ) (t C : ℝ) : Prop where
  atom : ∀ k, √t*p k ≤ C
  grad : ∀ k l : ℤ, t*|p k-p l| ≤ C*|(k:ℝ)-l|
  bend : ∀ k h : ℤ, t*(√t*|p k-p (k-h)-(p (k+h)-p k)|) ≤ C*|(h:ℝ)|^2

theorem integer_one {b : ℤ} (hb : b ≠ 0) : 1 ≤ |(b:ℝ)| := by
  have hh : 1 ≤ |b| := by have := abs_pos.mpr hb;omega
  exact_mod_cast hh

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem short_shape (U : Ω → ℤ) (ht : 1 ≤ T) (hc : 4*T^2 ≤ C) :
    Shape (hitProb μ U) T C := by
  have hh := zero_lt_one.trans_le ht
  have hl : √T ≤ T := by nlinarith [sq_sqrt hh.le,one_le_sqrt.mpr ht]
  have hC : T ≤ C := by nlinarith
  have h₀ (k l) : |hitProb μ U k-hitProb μ U l| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hit_nonneg μ U k, hit_nonneg μ U l, hit_le_one μ U k,hit_le_one μ U l]
  refine ⟨fun k ↦ (mul_le_of_le_one_right (sqrt_nonneg _) (hit_le_one ..)).trans
    (hl.trans hC),?_,?_⟩
  · intro k l
    by_cases h : k = l
    · simp [h]
    have he := integer_one (sub_ne_zero.mpr h)
    rw [Int.cast_sub] at he
    exact (mul_le_of_le_one_right hh.le (h₀ k l)).trans
      (hC.trans (le_mul_of_one_le_right (hh.le.trans hC) he))
  intro k h
  by_cases hh' : h = 0
  · simp [hh']
  have hu := (abs_sub _ _).trans (add_le_add (h₀ k (k-h)) (h₀ (k+h) k))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hl hu (abs_nonneg _) hh.le) hh.le).trans ?_
  exact le_trans (by linarith : T*(T*(1+1)) ≤ C)
    (le_mul_of_one_le_right (hh.le.trans hC) (one_le_pow₀ (integer_one hh')))

def plain (k : ℤ) : Unit → ℤ := fun _ ↦ k

variable {α : Type*} [Countable α] {ν : α → ℝ} {Y₀ : α → Unit → ℤ}
  {m₀ : Unit → ℝ} {V : Matrix Unit Unit ℝ} {t d K : ℝ} {p : ℤ → ℝ}
  (Q : FourierControl ν Y₀ m₀ V t d K 1)
  (he : ∀ k, prob ν (fun z ↦ Y₀ z = plain k) = p k)

include Q he in
theorem smooth_shape (hc : ∀ i, i ≤ 2 → kernelPrice Unit d i ≤ C) : Shape p t C := by
  constructor
  · intro k
    simpa only [he,Fintype.card_unit,pow_one] using (Q.peak (plain k)).trans (hc 0 (by decide))
  · intro k l
    have hh := Q.translation (plain l) (plain k)
    rw [he,he,Fintype.card_unit,pow_one,←mul_assoc,mul_self_sqrt (zero_le_one.trans Q.duration),
      abs_sub_comm] at hh
    have hh' : tiltRadius (toRealVec (plain k)-toRealVec (plain l)) = |(k:ℝ)-l| := by
      simp [tiltRadius,toRealVec,plain]
    rw [hh',mul_comm _ (kernelPrice ..)] at hh
    exact hh.trans ( mul_le_mul_of_nonneg_right (hc 1 (by decide)) (abs_nonneg _))
  intro k h
  have hh := Q.curvature (plain k) (plain h)
  simp only [show plain k - plain h = plain (k-h) from rfl,
    show plain k + plain h = plain (k+h) from rfl,he,Fintype.card_unit,pow_one] at hh
  have hh' : tiltRadius (toRealVec (plain h)) = |(h:ℝ)| := by simp [tiltRadius,toRealVec,plain]
  rw [hh',mul_comm (|(h:ℝ)|^2)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hc 2 le_rfl) (sq_nonneg _))

end Short

end
end
end PolynomialVisits
