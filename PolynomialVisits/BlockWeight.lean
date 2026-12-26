module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discrete subprobabilities and their mass on the blocks of a partition -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

structure Weight (f : α → ℝ) : Prop where
  pos : ∀ a, 0 ≤ f a
  sum : Summable f

def block (f : α → ℝ) (A : α → γ) (c : γ) (a : α) := if A a = c then f a else 0
def total (f : α → ℝ) (A : α → γ) (c : γ) := ∑' a, block f A c a

theorem Weight.of_sum (hf : ∀ a, 0 ≤ f a) {x : ℝ} (hs : HasSum f x) : Weight f :=
  ⟨hf,hs.summable⟩

theorem Weight.smaller (hf : Weight f) (hn : ∀ a, 0 ≤ μ a) (hm : ∀ a, μ a ≤ f a) :
    Weight μ := ⟨hn,Summable.of_nonneg_of_le hn hm hf.sum⟩

theorem Weight.cut (hf : Weight f) (A : α → γ) (c : γ) : Weight (block f A c) :=
  hf.smaller (fun a ↦ by unfold block; split <;> simp [hf.pos])
    (fun a ↦ by unfold block; split <;> simp [hf.pos])

theorem Weight.on_block (hf : Weight f) (A : α → γ) (c : γ) :
    HasSum (block f A c) (total f A c) := (hf.cut A c).sum.hasSum

theorem Weight.nonneg (hf : Weight f) (A : α → γ) (c : γ) :
    0 ≤ total f A c := tsum_nonneg (hf.cut A c).pos

theorem Weight.atom (hf : Weight f) (A : α → γ) (a : α) : f a ≤ total f A (A a) := by
  have hw := hf.cut A (A a)
  have he := hw.sum.le_tsum a (fun a _ ↦ hw.pos a)
  simpa only [total,block,↓reduceIte] using he

def paid (f : α → ℝ) (g : β → ℝ) (A : α → γ) (B : β → γ) (a : α) :=
  f a * total g B (A a) / max (total f A (A a)) (total g B (A a))

theorem paid_bounds (hf : Weight f) (hg : Weight g) (A : α → γ) (B : β → γ) (a : α) :
    0 ≤ paid f g A B a ∧ paid f g A B a ≤ f a := by
  have ha := hf.pos a
  have hb := hg.nonneg B (A a)
  have hm := le_max_right (total f A (A a)) (total g B (A a))
  have hd := hb.trans hm
  unfold paid
  refine ⟨div_nonneg (mul_nonneg ha hb) hd,?_⟩
  rcases hd.eq_or_lt with he|he
  · rw [←he,div_zero]; exact ha
  exact (div_le_iff₀ he).mpr (mul_le_mul_of_nonneg_left hm ha)

theorem spent (hf : Weight f) (hg : Weight g) (a : α)
    (h : total f A (A a) ≤ total g B (A a)) :
    paid f g A B a = f a := by
  rw [paid,max_eq_right h]
  rcases (hg.nonneg B (A a)).eq_or_lt with he|he
  · rw [←he,div_zero]
    exact (hf.pos a).antisymm ((hf.atom A a).trans (h.trans he.ge))
  exact mul_div_cancel_right₀ _ he.ne'

def balance (f : α → ℝ) (g : β → ℝ) (A : α → γ) (B : β → γ) (a : α) :=
  f a - paid f g A B a

theorem balance_weight (hf : Weight f) (hg : Weight g) (A : α → γ) (B : β → γ) :
    Weight (balance f g A B) :=
  hf.smaller (fun a ↦ sub_nonneg.mpr (paid_bounds hf hg A B a).2)
    (fun a ↦ sub_le_self _ (paid_bounds hf hg A B a).1)

end
end
end PolynomialVisits.Matching
