module

public import PolynomialVisits.MatchedLaw
public import PolynomialVisits.EventBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gluing along a common marginal, including zero atoms -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

theorem extend_common (hμ : Weight μ) (hν : Weight ν)
    (h : ∀ c, total μ A c = total ν B c) :
    ∃ R : Allocation μ ν, R.Complete ∧ R.Same A B := by
  let R := start hμ hν
  have he : R.Same A B := fun _ _ _ ↦ rfl
  refine ⟨R.fill A B,⟨?_,?_⟩,he.fill⟩
  · intro a
    change μ a - paid μ ν A B a = 0
    rw [spent hμ hν a (h _).le,sub_self]
  intro b
  change ν b - paid ν μ B A b = 0
  rw [spent hν hμ b (h _).ge,sub_self]

theorem Allocation.Complete.row_sum {R : Allocation μ ν} (h : R.Complete) (a : α) :
    HasSum (R.flow a) (μ a) := by
  have he := R.row a
  rwa [h.1,sub_zero] at he

theorem Allocation.Complete.col_sum {R : Allocation μ ν} (h : R.Complete) (b : β) :
    HasSum (fun a ↦ R.flow a b) (ν b) := by
  have he := R.col b
  rwa [h.2,sub_zero] at he

theorem Allocation.Complete.first {R : Allocation μ ν} (h : R.Complete)
    (hμ : Weight μ) (a : α) : total R.law Prod.fst a = μ a := by
  rw [total_as_prob,h.left_event hμ (fun x ↦ x = a)]
  simp [prob,part]

theorem Allocation.Complete.last {R : Allocation μ ν} (h : R.Complete)
    (hμ : Weight μ) (b : β) : total R.law Prod.snd b = ν b := by
  rw [total_as_prob,h.right_event hμ (fun y ↦ y = b)]
  simp [prob,part]

theorem glue {ρ : γ → ℝ} {R : Allocation μ ν} {S : Allocation ν ρ}
    (hR : R.Complete) (hS : S.Complete) (hμ : Weight μ) (hν : Weight ν) :
    ∃ T : Allocation R.law S.law, T.Complete ∧ T.Same Prod.snd Prod.fst :=
  extend_common (R.weight hμ) (S.weight hν)
    (fun b ↦ (hR.last hμ b).trans (hS.first hν b).symm)

theorem Weight.finite_union {ι : Type*} (hw : Weight μ) (S : Finset ι) (H : ι → α → Prop) :
    prob μ (fun x ↦ ∃ i ∈ S, H i x) ≤ ∑ i ∈ S, prob μ (H i) := by
  induction S using Finset.induction_on with
  | empty => simp [prob,Matching.part]
  | @insert i T hi ih =>
    rw [sum_insert hi]
    refine le_trans (hw.union_le ?_) (add_le_add le_rfl ih)
    intro x h
    obtain ⟨j,hj,h⟩ := h
    rcases mem_insert.mp hj with rfl|hj
    · exact Or.inl h
    exact Or.inr ⟨j,hj,h⟩

end
end
end PolynomialVisits.Matching
