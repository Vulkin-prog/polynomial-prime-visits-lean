module

public import PolynomialVisits.RankinPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling the prime-power product of a random list -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}

theorem tilt_product (hp : ∀ p ∈ T, p.Prime) (a : T → ι → ℕ) (γ : ℝ) :
    distribution P s T a * exp (γ * log (bill a)) =
      ∏ p : T, exactMass P s p (a p) * exp (γ * log p.val) ^ high (a p) := by
  rw [distribution,bill,Nat.cast_prod,log_prod (fun p _ ↦
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp _ p.2).ne_zero)),
    mul_sum,exp_sum,←prod_mul_distrib]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_pow,log_pow,mul_left_comm,exp_natCast_mul]

theorem RootLimit.total_moment (H : RootLimit P C) (h : Regime C c L u₀)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (s : ι → ℤ) (V : Finset (T → ι → ℕ)) :
    ∑ a ∈ V, distribution P s T a * exp (rankin u₀ L * log (bill a)) ≤
      exp (C * √(2+u₀) * log (2+u₀)) := by
  let f (p : T) (u : ι → ℕ) := exactMass P s p u *
    exp (rankin u₀ L * log p.val) ^ high u
  have hf (p : T) (u) : 0 ≤ f p u :=
    mul_nonneg (exact_nonneg (hp _ p.2) P s u) (by positivity)
  have hc := H.pos
  have hu := h.pos
  have hl := h.length
  have hr := (rankin_range h).1
  simp_rw [tilt_product hp]
  refine (finite_mass_le hf V).trans ((prod_le_prod₀
    (fun p _ ↦ sum_nonneg fun u _ ↦ hf p u)
    (fun p _ ↦ H.local_moment h (hp _ p.2) (hb _ p.2) s _)).trans ?_)
  rw [←exp_sum,exp_le_exp,←mul_sum]
  have hw : (∑ p : T, log p.val * (p.val:ℝ)⁻¹) ≤ 2*(L/u₀) :=
    (sum_attach T (fun p ↦ log p * (p:ℝ)⁻¹)).trans_le (log_cost (by positivity) hp hb)
  refine (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 4*C * √(2+u₀) * rankin u₀ L by positivity)).trans ?_
  unfold rankin
  apply le_of_eq
  field_simp
  ring

theorem rankin_gain (h : Regime C (σ/2000) L u₀) :
    exp (C * √(2+u₀) * log (2+u₀)) ≤
      loss (σ/2000) u₀ * exp (rankin u₀ L * (σ*L/100)) := by
  have hu := h.pos
  have hl := h.length
  have hσ : 0 < σ := by linarith [h.rate]
  have hp : 0 < 2+u₀ := by linarith
  have hr : 0 < √(2+u₀) := by positivity
  have hx : log (2+u₀) ≤ 2 * √(2+u₀) := by
    linarith [log_sqrt hp.le,log_le_sub_one_of_pos hr]
  have ha := mul_le_mul_of_nonneg_right h.band hr.le
  have he : log (2+u₀) * √(2+u₀) ≤ 6*u₀ := by
    nlinarith [mul_le_mul_of_nonneg_right hx hr.le,sq_sqrt hp.le,h.size]
  have hh : C * √(2+u₀) ≤ σ * u₀ / 1600 := by
    linarith [mul_le_mul_of_nonneg_left he hσ.le, mul_pos hσ hu]
  rw [loss,←exp_add,exp_le_exp,show rankin u₀ L * (σ*L/100) =
    σ/800 * u₀ * log (2+u₀) by unfold rankin; field_simp; ring]
  have hw := zero_lt_one.trans_le h.weight
  linarith [mul_le_mul_of_nonneg_right hh hw.le,(mul_pos (mul_pos hσ hu) hw)]

end
end
end PolynomialVisits.Valuations
