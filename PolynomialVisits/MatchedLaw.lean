module

public import PolynomialVisits.NestedAllocation
public import PolynomialVisits.EventWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact marginals and the signed defect identity -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

namespace Allocation
variable {R : Allocation μ ν}

def law (R : Allocation μ ν) := Function.uncurry R.flow

theorem weight (R : Allocation μ ν) (hμ : Weight μ) : Weight R.law :=
  ⟨fun z ↦ R.pos z.1 z.2,R.summable hμ⟩

theorem Complete.sum (hc : R.Complete) (hμ : Weight μ) :
    HasSum R.law (∑' a, μ a) := by
  have hw := R.weight hμ
  have he : (∑' z, R.law z) = ∑' a, μ a := by
    rw [hw.sum.tsum_prod]
    exact tsum_congr fun a ↦ (R.row a).tsum_eq.trans (by rw [hc.1,sub_zero])
  exact he ▸ hw.sum.hasSum

theorem Complete.left_event (hc : R.Complete) (hμ : Weight μ) (H : α → Prop) :
    prob R.law (fun z ↦ H z.1) = prob μ H := by
  rw [prob,((R.weight hμ).part _).sum.tsum_prod]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : H a
  · simpa [part,ha,law,hc.1] using (R.row a).tsum_eq
  simp [part,ha]

theorem Complete.right_event (hc : R.Complete) (hμ : Weight μ) (H : β → Prop) :
    prob R.law (fun z ↦ H z.2) = prob ν H := by
  have hs := ((R.weight hμ).part (fun z ↦ H z.2)).sum
  rw [prob,hs.tsum_prod,← Summable.tsum_comm
    (f := fun a b ↦ part R.law (fun z ↦ H z.2) (a,b)) hs]
  refine tsum_congr fun b ↦ ?_
  by_cases hb : H b
  · simpa [part,hb,law,hc.2] using (R.col b).tsum_eq
  simp [part,hb]

/-- At each saturated block the unmatched model mass is exactly the
positive part of the model excess. -/
theorem Saturated.defect (hs : R.Saturated A B) (hc : R.Complete) (hμ : Weight μ) (c : γ) :
    prob R.law (fun z ↦ A z.1 ≠ B z.2 ∧ B z.2 = c) =
      max (total ν B c - total μ A c) 0 := by
  let L (z : α × β) := A z.1 = c
  let G (z : α × β) := B z.2 = c
  have hw := R.weight hμ
  have hl := (hc.left_event hμ (fun a ↦ A a = c)).symm.trans (hw.split L G)
  have hg := (hc.right_event hμ (fun b ↦ B b = c)).symm.trans (hw.split G L)
  have he : (fun z ↦ G z ∧ L z) = (fun z ↦ L z ∧ G z) := by
    funext; exact propext and_comm
  rw [he] at hg
  have hq : (fun z : α × β ↦ A z.1 ≠ B z.2 ∧ B z.2 = c) =
      (fun z ↦ G z ∧ ¬L z) := by
    funext z
    by_cases h : B z.2 = c <;> simp [L,G,h]
  rw [hq,total_as_prob,total_as_prob,hl,hg]
  rcases hs c with h|h
  · have hh : prob R.law (fun z ↦ L z ∧ ¬G z) = 0 :=
      prob_zero fun z hz ↦ (h z.1 hz.1).2 z.2 hz.2
    rw [hh,add_zero,add_sub_cancel_left,max_eq_left (hw.prob_nonneg _)]
  · have hh : prob R.law (fun z ↦ G z ∧ ¬L z) = 0 :=
      prob_zero fun z hz ↦ (h z.2 hz.1).2 z.1 hz.2
    rw [hh,add_zero,max_eq_right (by linarith [hw.prob_nonneg (fun z ↦ L z ∧ ¬G z)])]

end Allocation

end
end
end PolynomialVisits.Matching
