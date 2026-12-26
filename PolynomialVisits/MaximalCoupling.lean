module

public import PolynomialVisits.MatchedLaw
public import PolynomialVisits.EventBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Diagonal masses for a maximal coupling on a countable space -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

def Maximal (R : Allocation μ f) := R.Complete ∧ R.Saturated id id

theorem maximal_exists (hμ : Weight μ) (hf : Weight f)
    (he : (∑' a, μ a) = ∑' a, f a) : ∃ R : Allocation μ f, Maximal R := by
  let R := start hμ hf
  have hh : R.Same (id : α → α) id := fun _ _ _ ↦ rfl
  exact ⟨(R.fill id id).finish,(R.fill id id).complete_finish hμ hf he,
    hh.saturate.persist _ _⟩

theorem total_id (f : α → ℝ) (a : α) : total f id a = f a := by
  rw [total,tsum_eq_single a]
  · simp [block]
  intro x hx
  simp [block,hx]

theorem Maximal.diagonal {R : Allocation μ f} (h : Maximal R) (hμ : Weight μ) (a : α) :
    R.law (a,a) = min (μ a) (f a) := by
  have he := h.2.defect h.1 hμ a
  rw [total_id,total_id] at he
  let A (z : α × α) := z.2 = a
  let B (z : α × α) := z.1 = z.2
  have ha := (h.1.right_event hμ (fun b ↦ b = a)).symm.trans ((R.weight hμ).split A B)
  have ht : prob f (fun b ↦ b = a) = f a := total_id f a
  have hh : prob R.law (fun z ↦ A z ∧ ¬B z) = max (f a - μ a) 0 := by
    simpa only [A,B,id_eq,and_comm,Ne] using he
  have hd : prob R.law (fun z ↦ A z ∧ B z) = R.law (a,a) := by
    rw [prob,tsum_eq_single (a,a)]
    · simp [part,A,B]
    intro x hx
    have hg : ¬(A x ∧ B x) := fun h ↦ hx (Prod.ext (h.2.trans h.1) h.1)
    exact ite_eq_right hg
  rw [ht,hh,hd] at ha
  rcases le_total (μ a) (f a) with hh|hh
  · rw [max_eq_left (sub_nonneg.mpr hh)] at ha
    rw [min_eq_left hh]
    linarith
  rw [max_eq_right (sub_nonpos.mpr hh)] at ha
  rw [min_eq_right hh]
  linarith

theorem Maximal.failed {R : Allocation μ f} (h : Maximal R) (hμ : Weight μ)
    (hs : HasSum μ 1) (E : α × α → Prop) (T : Finset α)
    (ht : ∀ a ∈ T, ¬E (a,a)) :
    prob R.law E ≤ 1 - ∑ a ∈ T, min (μ a) (f a) := by
  let d (a : α) := (a,a)
  have hd : Function.Injective d := fun _ _ h ↦ congrArg Prod.fst h
  have hw := R.weight hμ
  have he := hw.split (fun _ ↦ True) E
  have hh : prob R.law (fun _ ↦ True) = 1 := by
    simpa [prob,part,hs.tsum_eq] using (h.1.sum hμ).tsum_eq
  simp only [hh,true_and] at he
  rw [le_sub_iff_add_le,he]
  refine add_le_add le_rfl ?_
  have hp := hw.event (fun z ↦ ¬E z)
  refine le_trans ?_ ((hp.summable.sum_le_tsum (T.image d)
    (fun z _ ↦ (hw.part _).pos z)).trans_eq hp.tsum_eq)
  rw [sum_image hd.injOn]
  exact sum_le_sum fun a ha ↦ by simp [part,d,ht a ha,h.diagonal hμ]

end
end
end PolynomialVisits.Matching
