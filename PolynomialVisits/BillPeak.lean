module

public import PolynomialVisits.PrimeTilts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A local Rankin bound with the full cost of the cell -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {R : Matched P s E W} {m : ι → Bool} {Y : ℕ → ℝ}

variable {A H₀ D₀ F J G : ℝ}
  (H : RootLimit P C) (h : Regime C (σ/2000) L u₀)
  (hf : RateError P B F) (hd : Carrier P s d)
  (ha : 0 ≤ A) (hr : log d ≤ A*L) (hl : 1 ≤ log L)
  (ht : 32 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t) (hu : u₀ ≤ 2*t^2)
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {U : T → (ι → ℕ) → ℝ} {D : T → ℝ} {η₀ : ℝ}

variable (h₀ : onset ι C A B F ≤ t) (hT : band L t u₀ ⊆ T)
  (hφ : Lifts φ l)
  {a₀ : κ → ℤ}
variable {w₀ : T → ℝ} (hp : ∀ p ∈ T, p.Prime)
  (hw : ∀ p, 1 ≤ w₀ p) (hratio : ∀ p : T, w₀ p / p.val ≤ 3/4)
variable (hb : ∀ p ∈ T, log p ≤ L/u₀)

include h hp hb in
theorem bill_price :
    (∏ p : T, powerCost C (fun q ↦ exp (rankin u₀ L * log q.val)) p) ≤
      loss (σ/2000) u₀ * exp (rankin u₀ L * (σ*L/100)) := by
  have hc := h.constant
  have hu := h.pos
  have hL := h.length
  have hz' := (rankin_range h).1
  refine le_trans ?_ (rankin_gain h)
  simp only [powerCost,←exp_sum,exp_le_exp]
  have hw : (∑ p : T, log p.val * (p.val:ℝ)⁻¹) ≤ 2*(L/u₀) :=
    (sum_attach T (fun p ↦ log p * (p:ℝ)⁻¹)).trans_le (log_cost (by positivity) hp hb)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 4*C * √(2+u₀) * rankin u₀ L by positivity)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    have he := (rankin_local h (hp _ p.2) (hb _ p.2)).2.2
    rw [div_eq_mul_inv]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (show 0 ≤ 4*C by positivity)) (by positivity : 0 ≤ (p.val:ℝ)⁻¹)) ?_
    exact le_of_eq (by ring)
  · unfold rankin
    exact le_of_eq (by field_simp; ring)

include H h hf hd ha hr hl hz hu h₀ hT hφ hp hb in
theorem atomb (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (distribution P s T)
        (fun a ↦ level φ L t m a = k ∧ exp (σ*L/100) < bill a) ≤
      loss (σ/2000) u₀ * localBound l C := by
  refine power_peak H h hf hd ha hr hl hz hu h₀ hT hφ hp
    (w₀ := fun p ↦ exp (rankin u₀ L * log p.val))
    (fun p ↦ (rankin_local h (hp _ p.2) (hb _ p.2)).1)
    (fun p ↦ (rankin_local h (hp _ p.2) (hb _ p.2)).2.1)
    m k _ (exp_pos _) ?_ (bill_price h hp hb)
  intro a h'
  change exp _ < (bill a:ℝ) at h'
  have ha' := (lt_log_iff_exp_lt (lt_trans (exp_pos _) h')).mpr h'
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ha'.le (rankin_range h).1.le))
    (distribution_nonneg hp P s a)) ?_
  exact (tilt_product hp a (rankin u₀ L)).le

end
end
end PolynomialVisits.Valuations
