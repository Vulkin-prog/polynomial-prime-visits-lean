module

public import PolynomialVisits.PrimeLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exponential moment for one prime, uniform over valuation lists -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}

def rankin (u L : ℝ) := u * log (2+u) / (8*L)

theorem rankin_range (h : Regime C c L u₀) :
    0 < rankin u₀ L ∧ rankin u₀ L ≤ 1/4 := by
  have hw : 0 < log (2+u₀) := zero_lt_one.trans_le h.weight
  have hu := h.pos
  have hl := h.length
  unfold rankin
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith [h.range])⟩

theorem rankin_local (h : Regime C c L u₀) (hp : p.Prime) (hb : log p ≤ L/u₀) :
    let t := exp (rankin u₀ L * log p)
    1 ≤ t ∧ t / (p:ℝ) ≤ 3/4 ∧ t - 1 ≤ √(2+u₀) * (rankin u₀ L * log p) := by
  let t := exp (rankin u₀ L * log p)
  obtain ⟨hr,hm⟩ := rankin_range h
  have hu := h.pos
  have hl := h.length
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hlog := log_nonneg (show (1:ℝ) ≤ p by linarith)
  have he : 1 ≤ t := one_le_exp_iff.mpr (mul_nonneg hr.le hlog)
  have ht : t^2 = exp (2 * rankin u₀ L * log p) := by
    rw [sq,show 2 * rankin u₀ L * log p =
      rankin u₀ L * log p + rankin u₀ L * log p by ring,exp_add]
  have ha : t^2 ≤ p := by
    rw [ht,←le_log_iff_exp_le hp₀]
    exact mul_le_of_le_one_left hlog (by linarith)
  have hq : t^2 ≤ 2+u₀ := by
    rw [ht,←le_log_iff_exp_le (by positivity)]
    calc
      _ ≤ 2 * rankin u₀ L * (L/u₀) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = log (2+u₀)/4 := by unfold rankin; field_simp; ring
      _ ≤ _ := by linarith [h.weight]
  have hq' := le_sqrt_of_sq_le hq
  have hw : t - 1 ≤ t * (rankin u₀ L * log p) := by
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-(rankin u₀ L * log p)))
      (zero_le_one.trans he)
    rw [show t * exp (-(rankin u₀ L * log p)) = 1 by
      unfold t; rw [←exp_add,add_neg_cancel,exp_zero]] at hh
    linarith
  refine ⟨he,(div_le_iff₀ hp₀).mpr ?_, hw.trans
    (mul_le_mul_of_nonneg_right hq' (mul_nonneg hr.le hlog))⟩
  change t ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h₂ hp₀.le]

theorem RootLimit.local_moment (H : RootLimit P C) (h : Regime C c L u₀)
    (hp : p.Prime) (hb : log p ≤ L/u₀) (s : ι → ℤ) (V : Finset (ι → ℕ)) :
    ∑ u ∈ V, exactMass P s p u * exp (rankin u₀ L * log p)^(high u) ≤
      exp (4*C * √(2+u₀) * rankin u₀ L * (log p * (p:ℝ)⁻¹)) := by
  obtain ⟨ha,hb',hc⟩ := rankin_local h hp hb
  refine (H.exact_exp hp s V ha hb').trans (exp_le_exp.mpr ?_)
  rw [div_eq_mul_inv]
  calc
    _ ≤ 4*C * (√(2+u₀) * (rankin u₀ L * log p)) * (p:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
        (mul_nonneg (by norm_num) H.pos)) (by positivity)
    _ = _ := by ring

end
end
end PolynomialVisits.Valuations
