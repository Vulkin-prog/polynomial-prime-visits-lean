module

public import PolynomialVisits.TailWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Changing countable spaces without losing a moment bound -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}
variable {K L C : ℝ} {F G : α → ℝ} {H : β → ℝ}

theorem Moment.finite (h : Moment μ F K) (hw : Weight μ) (hF : ∀ a, 0 ≤ F a)
    (S : Finset α) : ∑ a ∈ S, μ a * F a ≤ K :=
  (h.1.sum_le_tsum S (fun a _ ↦ mul_nonneg (hw.pos a) (hF a))).trans h.2

theorem Moment.weaken (h : Moment μ F K) (hk : K ≤ L) : Moment μ F L :=
  ⟨h.1,h.2.trans hk⟩

theorem Moment.scale (h : Moment μ F K) (hc : 0 ≤ C) :
    Moment μ (fun x ↦ C * F x) (C * K) := by
  simp only [Moment,mul_left_comm (μ _) C]
  exact ⟨h.1.mul_left C,(tsum_mul_left ..).le.trans (mul_le_mul_of_nonneg_left h.2 hc)⟩

theorem Moment.add (h : Moment μ F K) (hg : Moment μ G L) :
    Moment μ (fun x ↦ F x + G x) (K+L) := by
  simp only [Moment,mul_add]
  exact ⟨h.1.add hg.1,(h.1.tsum_add hg.1).le.trans (add_le_add h.2 hg.2)⟩

theorem Moment.pull (h : Moment ν H K) (hw : Weight μ) (hH : ∀ b, 0 ≤ H b)
    (f : α → β) (hf : ∀ b, prob μ (fun a ↦ f a = b) = ν b) :
    Moment μ (fun x ↦ H (f x)) K := by
  have hv : Weight ν := by
    have he : ν = total μ f := funext fun b ↦ (hf b).symm.trans (total_as_prob ..).symm
    rw [he]
    exact hw.map f
  refine finite_moment hw (fun _ ↦ hH _) fun S ↦ ?_
  rw [←sum_fiberwise_of_maps_to (g := f) (t := S.image f)
    (fun x hx ↦ mem_image_of_mem _ hx)]
  refine (sum_le_sum fun b _ ↦ ?_).trans (h.finite hv hH _)
  let E := fun a ↦ f a = b
  rw [←hf b]
  have he := (hw.event E).mul_right (H b)
  refine (sum_le_sum fun a ha ↦ ?_).trans ((he.summable.sum_le_tsum _
    (fun a _ ↦ mul_nonneg ((hw.part E).pos a) (hH b))).trans_eq he.tsum_eq)
  have hh := (mem_filter.mp ha).2
  simp [Matching.part,E,hh]

theorem Moment.mono (h : Moment μ F K) (hw : Weight μ)
    (hG : ∀ a, 0 ≤ G a) (hGF : ∀ a, G a ≤ F a) :
    Moment μ G K := by
  refine finite_moment hw hG fun S ↦ ?_
  exact (sum_le_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hGF a) (hw.pos a))).trans
    (h.finite hw (fun a ↦ (hG _).trans (hGF a)) S)

theorem sum_push (H : β → ℝ)
    (f : α → β) (hf : ∀ b, prob μ (fun a ↦ f a = b) = ν b)
    (hs : Summable (fun a ↦ μ a * H (f a))) :
    HasSum (fun b ↦ ν b * H b) (∑' a, μ a * H (f a)) := by
  refine (hs.hasSum.tsum_fiberwise f).congr_fun fun b ↦ ?_
  rw [_root_.tsum_subtype (f := fun a ↦ μ a * H (f a)),←hf b,prob,←tsum_mul_right]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : f a = b <;> simp [Set.indicator,Matching.part,ha]

theorem Moment.push (f : α → β) (h : Moment μ (fun a ↦ H (f a)) K)
    (hf : ∀ b, prob μ (fun a ↦ f a = b) = ν b) :
    Moment ν H K := by
  have he := sum_push H f hf h.1
  exact ⟨he.summable,he.tsum_eq.le.trans h.2⟩

end
end
end PolynomialVisits.Matching
