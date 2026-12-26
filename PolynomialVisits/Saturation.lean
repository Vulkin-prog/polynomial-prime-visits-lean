module

public import PolynomialVisits.BlockMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A saturated cell stays saturated under all further matchings -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

namespace Allocation
variable (R : Allocation μ ν)

def Same (A : α → γ) (B : β → γ) :=
  ∀ a b, A a ≠ B b → R.flow a b = 0

def Saturated (A : α → γ) (B : β → γ) :=
  ∀ c, (∀ a, A a = c → R.left a = 0 ∧ ∀ b, B b ≠ c → R.flow a b = 0) ∨
       (∀ b, B b = c → R.right b = 0 ∧ ∀ a, A a ≠ c → R.flow a b = 0)

variable {R}

theorem Same.coarser (hs : R.Same A B) (h : ∀ a b, A a = B b → U a = V b) :
    R.Same U V :=
  fun a b he ↦ hs a b (mt (h a b) he)

theorem Same.fill (hs : R.Same A B) : (R.fill A B).Same A B := by
  intro a b hab
  simp [Allocation.fill,inside,hab,hs a b hab]

theorem Same.saturate (hs : R.Same A B) : (R.fill A B).Saturated A B := by
  intro c
  rcases le_total (total R.left A c) (total R.right B c) with h|h
  · left
    intro a ha
    refine ⟨?_,fun b hb ↦ hs.fill a b (by rwa [ha,ne_comm])⟩
    change balance R.left R.right A B a = 0
    rw [balance,spent R.lw R.rw a (by rwa [ha]),sub_self]
  · right
    intro b hb
    refine ⟨?_,fun a ha ↦ hs.fill a b (by rwa [hb])⟩
    change balance R.right R.left B A b = 0
    rw [balance,spent R.rw R.lw b (by rwa [hb]),sub_self]

theorem Saturated.persist (hs : R.Saturated A B) (U : α → δ) (V : β → δ) :
    (R.fill U V).Saturated A B := by
  intro c
  rcases hs c with h|h
  · left
    intro a ha
    obtain ⟨hl,hr⟩ := h a ha
    constructor
    · simp [Allocation.fill,balance,paid,hl]
    intro b hb
    simp [Allocation.fill,inside,hl,hr b hb]
  · right
    intro b hb
    obtain ⟨hl,hr⟩ := h b hb
    constructor
    · simp [Allocation.fill,balance,paid,hl]
    intro a ha
    simp [Allocation.fill,inside,hl,hr a ha]

end Allocation

end
end
end PolynomialVisits.Matching
