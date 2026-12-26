module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Squared relative error on a finite family of cells -/

namespace PolynomialVisits
open Finset Filter
open scoped Topology

@[expose] public section
noncomputable section

variable {κ : Type*} {T : Finset κ} {p q : κ → ℝ} {D : ℝ} {f g : κ → ℂ}

def errorSq (T : Finset κ) (p : κ → ℝ) (f : κ → ℂ) : ℝ :=
  ∑ x ∈ T, ‖f x‖ ^ 2 / p x

theorem errorSq_congr (he : ∀ x ∈ T, f x = g x) :
    errorSq T p f = errorSq T p g := sum_congr rfl fun x hx ↦ by rw [he x hx]

theorem errorSq_compare (hp : ∀ x ∈ T, 0 < p x) (hq : ∀ x ∈ T, 0 < q x)
    (he : ∀ x ∈ T, q x ≤ D * p x) (f : κ → ℂ) :
    errorSq T p f ≤ D * errorSq T q f := by
  rw [errorSq, errorSq, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have h1 := hp x hx
  have h2 := hq x hx
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
  exact (mul_le_mul_of_nonneg_left (he x hx) (sq_nonneg ‖f x‖)).trans_eq (by ring)

theorem errorSq_add (hp : ∀ x ∈ T, 0 ≤ p x) (f g : κ → ℂ) :
    errorSq T p (fun x ↦ f x + g x) ≤ 2 * (errorSq T p f + errorSq T p g) := by
  rw [errorSq, errorSq, errorSq, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  rw [← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (hp x hx)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2).trans ?_
  linarith [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem errorSq_sub (hp : ∀ x ∈ T, 0 ≤ p x) (f g : κ → ℂ) :
    errorSq T p (fun x ↦ f x - g x) ≤ 2 * (errorSq T p f + errorSq T p g) := by
  simpa only [errorSq, sub_eq_add_neg, norm_neg] using errorSq_add hp f (fun x ↦ -g x)

theorem errorSq_symm (T : Finset κ) (p : κ → ℝ) (f g : κ → ℂ) :
    errorSq T p (fun x ↦ f x - g x) = errorSq T p (fun x ↦ g x - f x) :=
  sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]

theorem errorSq_triangle (hp : ∀ x ∈ T, 0 ≤ p x) (f g l : κ → ℂ) :
    errorSq T p (fun x ↦ f x - l x) ≤
      2 * (errorSq T p (fun x ↦ f x - g x) + errorSq T p (fun x ↦ g x - l x)) := by
  simpa only [sub_add_sub_cancel] using
    errorSq_add hp (fun x ↦ f x - g x) (fun x ↦ g x - l x)

theorem errorSq_tendsto {ι : Type*} {l : Filter ι} {u : ι → κ → ℂ}
    (hu : ∀ x ∈ T, Tendsto (fun n ↦ u n x) l (𝓝 (f x))) :
    Tendsto (fun n ↦ errorSq T p (u n)) l (𝓝 (errorSq T p f)) :=
  tendsto_finsetSum _ fun x hx ↦ ((hu x hx).norm.pow 2).div_const _

end
end
end PolynomialVisits
