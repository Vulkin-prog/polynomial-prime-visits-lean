module

public import PolynomialVisits.BlockWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Events and their disintegration for nonnegative discrete weights -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

def part (f : α → ℝ) (H : α → Prop) (a : α) := if H a then f a else 0
def prob (f : α → ℝ) (H : α → Prop) := ∑' a, part f H a

theorem Weight.part (hf : Weight f) (H : α → Prop) : Weight (Matching.part f H) :=
  hf.smaller (fun a ↦ by unfold Matching.part; split <;> simp [hf.pos])
    (fun a ↦ by unfold Matching.part; split <;> simp [hf.pos])

theorem Weight.event (hf : Weight f) (H : α → Prop) : HasSum (Matching.part f H) (prob f H) :=
  (hf.part H).sum.hasSum

theorem Weight.prob_nonneg (hf : Weight f) (H : α → Prop) :
    0 ≤ prob f H := tsum_nonneg (hf.part H).pos

theorem Weight.mono (hf : Weight f) {H K : α → Prop}
    (h : ∀ a, H a → K a) : prob f H ≤ prob f K := by
  refine hasSum_le (fun a ↦ ?_) (hf.event H) (hf.event K)
  by_cases ha : H a
  · simp [Matching.part,ha,h a ha]
  · simpa only [Matching.part,ite_eq_right ha] using (hf.part K).pos a

theorem Weight.split (hf : Weight f) (H K : α → Prop) :
    prob f H = prob f (fun a ↦ H a ∧ K a) + prob f (fun a ↦ H a ∧ ¬K a) := by
  apply (hf.event H).unique
  refine ((hf.event (fun a ↦ H a ∧ K a)).add (hf.event (fun a ↦ H a ∧ ¬K a))).congr_fun ?_
  intro a
  by_cases h : K a <;> simp [Matching.part,h]

theorem prob_zero {H : α → Prop} (h : ∀ a, H a → f a = 0) : prob f H = 0 := by
  have hp : part f H = fun _ ↦ 0 := by
    funext a
    by_cases ha : H a
    · simp [part,ha,h a ha]
    simp [part,ha]
  simp [prob,hp]

theorem total_as_prob (f : α → ℝ) (A : α → γ) (c : γ) :
    total f A c = prob f (fun a ↦ A a = c) := rfl

theorem Weight.partition (hf : Weight f) (A : α → γ) :
    HasSum (total f A) (∑' a, f a) := by
  refine (hf.sum.hasSum.tsum_fiberwise A).congr_fun fun c ↦ ?_
  rw [_root_.tsum_subtype]
  exact tsum_congr fun a ↦ by simp [Set.indicator,block]

theorem Weight.map (hf : Weight f) (A : α → γ) : Weight (total f A) :=
  ⟨hf.nonneg A,(hf.partition A).summable⟩

theorem event_partition (hf : Weight f) (H : α → Prop) (A : α → γ) :
    HasSum (fun c ↦ prob f (fun a ↦ H a ∧ A a = c)) (prob f H) := by
  refine ((hf.part H).partition A).congr_fun fun c ↦ ?_
  exact tsum_congr fun a ↦ by
    by_cases h : A a = c <;> simp [part,block,h]

end
end
end PolynomialVisits.Matching
