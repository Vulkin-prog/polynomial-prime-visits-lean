module

public import PolynomialVisits.EventBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lifting a change of probability from a marginal to the original sample space -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Matching
variable {α β : Type*} {μ ν : α → ℝ} {w g : β → ℝ} {A : α → β} {D : ℝ}

theorem tilt_total (μ : α → ℝ) (A : α → β) (g : β → ℝ) (b : β) :
    total (fun x ↦ μ x * g (A x)) A b = total μ A b * g b := by
  rw [total,total,←tsum_mul_right]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : A x = b <;> simp [block,hx]

theorem Weight.lift_density (hμ : Weight μ) (hw : Weight w) (hg : ∀ b, 0 ≤ g b)
    (ha : ∀ b, total μ A b * g b = w b) :
    Weight (fun x ↦ μ x * g (A x)) := by
  have hn (x : α) : 0 ≤ μ x * g (A x) := mul_nonneg (hμ.pos x) (hg _)
  refine ⟨hn,summable_of_sum_le hn (c := ∑' b, w b) ?_⟩
  intro V
  refine le_trans ?_ (hw.sum.sum_le_tsum (V.image A) fun b _ ↦ hw.pos b)
  rw [←sum_fiberwise_of_maps_to (t := V.image A) (g := A) (fun x hx ↦ mem_image_of_mem A hx)]
  refine sum_le_sum fun b _ ↦ ?_
  rw [←ha]
  have he : (∑ x ∈ V.filter (fun x ↦ A x = b), μ x * g (A x)) =
      (∑ x ∈ V.filter (fun x ↦ A x = b), μ x) * g b := by
    rw [sum_mul]
    exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (hg b)
  refine le_trans ?_ ((hμ.cut A b).sum.sum_le_tsum (V.filter (fun x ↦ A x = b))
    fun x _ ↦ (hμ.cut A b).pos x)
  exact sum_le_sum fun x hx ↦ by rw [block,ite_eq_left (mem_filter.mp hx).2]

theorem Weight.on_fibre (hμ : Weight μ) (hν : Weight ν)
    (B : α → β) (b : β) {H K : α → Prop} (hD : 0 ≤ D)
    (ht : ∀ x, H x → B x = b → K x ∧ μ x ≤ D * ν x) :
    prob μ (fun x ↦ H x ∧ B x = b) ≤ D * prob ν (fun x ↦ K x ∧ B x = b) := by
  refine hasSum_le (fun x ↦ ?_) (hμ.event _) ((hν.event _).mul_left D)
  by_cases h : H x ∧ B x = b
  · obtain ⟨hk,he⟩ := ht x h.1 h.2
    rw [Matching.part,ite_eq_left h,Matching.part,ite_eq_left (And.intro hk h.2)]
    exact he
  rw [Matching.part,ite_eq_right h]
  exact mul_nonneg hD ((hν.part _).pos x)

end Matching

end
end
end PolynomialVisits
