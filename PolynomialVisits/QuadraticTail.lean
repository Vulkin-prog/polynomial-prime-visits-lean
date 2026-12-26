module

public import PolynomialVisits.MomentVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential moments, Bernstein tails and arbitrary positive moments -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}
variable {K L C : ℝ} {F G : α → ℝ} {H : β → ℝ}

open Real
variable {θ w v t y r : ℝ}

theorem Moment.markov (hw : Weight μ) (h : Moment μ (fun x ↦ exp (θ * F x)) K) (hθ : 0 ≤ θ)
    (y : ℝ) : prob μ (fun x ↦ y ≤ F x) ≤ K * exp (-(θ*y)) := by
  let A (x) := y ≤ F x
  rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ h.2
  refine hasSum_le ?_ ((hw.event A).mul_right _) h.1.hasSum
  intro x
  by_cases hx : y ≤ F x
  · rw [Matching.part,ite_eq_left (show A x from hx)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hθ)) (hw.pos _)
  rw [Matching.part,ite_eq_right (show ¬A x from hx),zero_mul]
  exact mul_nonneg (hw.pos _) (exp_pos _).le

structure Quadratic (μ F : α → ℝ) (t w v K : ℝ) : Prop where
  weight : Weight μ
  nonneg : ∀ a, 0 ≤ F a
  size : 1 ≤ t
  width : 0 < w
  variance : 0 ≤ v
  cost : 0 ≤ K
  moment : ∀ θ : ℝ, 0 ≤ θ → θ ≤ w →
      Moment μ (fun x ↦ exp (θ * F x)) (K * exp (v*θ^2*t))

def bernstein (w v : ℝ) := min w (1/(2*(v+1)))

theorem bernstein_pos (hw : 0 < w) (hv : 0 ≤ v) : 0 < bernstein w v :=
  lt_min hw (by positivity)

theorem Quadratic.tail (h : Quadratic μ F t w v K) (hy : 0 ≤ y) :
    prob μ (fun x ↦ y ≤ F x) ≤ K * exp (-(bernstein w v/2*min (y^2/t) y)) := by
  have ht := zero_lt_one.trans_le h.size
  have hv := h.variance
  have hb := bernstein_pos h.width hv
  let θ := bernstein w v * min (y/t) 1
  have hh : 0 ≤ θ := mul_nonneg hb.le (le_min (by positivity) zero_le_one)
  have he : θ ≤ w := (mul_le_of_le_one_right hb.le (min_le_right ..)).trans (min_le_left ..)
  have h₁ : v*bernstein w v ≤ 1/2 := by
    have hu := (le_div_iff₀ (by positivity : 0 < 2*(v+1))).mp
      (show bernstein w v ≤ 1/(2*(v+1)) from min_le_right ..)
    linarith
  have h₂ : θ*t ≤ bernstein w v*y := by
    calc
      _ = bernstein w v*(min (y/t) 1*t) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp (min_le_left ..)) hb.le
  have h₃ : v*θ^2*t ≤ θ*y/2 := by
    have he' : v*(θ*t) ≤ y/2 := by
      linarith [mul_le_mul_of_nonneg_left h₂ hv,mul_le_mul_of_nonneg_right h₁ hy]
    linarith [mul_le_mul_of_nonneg_left he' hh]
  have h₄ : θ*y = bernstein w v * min (y^2/t) y := by
    unfold θ
    rw [mul_assoc,min_mul_of_nonneg _ _ hy,one_mul,div_mul_eq_mul_div,←sq]
  refine (Moment.markov h.weight (h.moment θ hh he) hh y).trans ?_
  rw [mul_assoc,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) h.cost

theorem Quadratic.scaled_exp (h : Quadratic μ F t w v K) :
    Moment μ (fun x ↦ exp (w * (F x / √t))) (K * exp (v*w^2)) := by
  have ht := zero_lt_one.trans_le h.size
  have hw := h.width
  have hh := h.moment (w/√t) (by positivity) (div_le_self hw.le (one_le_sqrt.mpr h.size))
  have he : v*(w/√t)^2*t = v*w^2 := by rw [div_pow,sq_sqrt ht.le];field_simp
  simpa only [he,div_mul_eq_mul_div,mul_div_assoc] using hh

theorem Quadratic.scaled_power (h : Quadratic μ F t w v K) (hr : 0 ≤ r) :
    Moment μ (fun x ↦ (F x/√t)^r) (powerCost r w * (K * exp (v*w^2))) := by
  have hw := h.width
  exact h.scaled_exp.dominate h.weight
    (fun x ↦ Real.rpow_nonneg (div_nonneg (h.nonneg x) (sqrt_nonneg _)) _)
    (by unfold powerCost; positivity)
    (fun x ↦ power_le_exp (div_nonneg (h.nonneg x) (sqrt_nonneg _)) hr hw)

theorem Quadratic.fourth (h : Quadratic μ F t w v K) :
    Moment μ (fun x ↦ F x ^ 4) (powerCost 4 w * (K * exp (v*w^2)) * t^2) := by
  have ht := zero_lt_one.trans_le h.size
  have hs := (h.scaled_power (by norm_num : (0:ℝ) ≤ 4)).scale (sq_nonneg t)
  have he (x : α) : t^2 * (F x / √t) ^ (4:ℝ) = F x ^ 4 := by
    rw [show (4:ℝ) = (4:ℕ) by norm_num,rpow_natCast]
    rw [div_pow,show (√t)^4 = t^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt ht.le]]
    field_simp
  rw [mul_comm _ (t^2)]
  simpa only [he] using hs

end
end
end PolynomialVisits.Matching
