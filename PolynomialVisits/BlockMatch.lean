module

public import PolynomialVisits.BlockWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matching within a single partition by rescaling the product of residual laws -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

def inside (f : α → ℝ) (g : β → ℝ) (A : α → γ) (B : β → γ) (a : α) (b : β) :=
  if A a = B b then
    f a * g b / max (total f A (A a)) (total g B (A a))
  else 0

theorem inside_flip (f : α → ℝ) (g : β → ℝ) (A : α → γ) (B : β → γ) (a : α) (b : β) :
    inside f g A B a b = inside g f B A b a := by
  by_cases h : A a = B b
  · simp [inside,h,max_comm,mul_comm]
  · simp [inside,h,Ne.symm h]

theorem inside_nonneg (hf : Weight f) (hg : Weight g) (A : α → γ) (B : β → γ)
    (a : α) (b : β) : 0 ≤ inside f g A B a b := by
  unfold inside
  split
  · exact div_nonneg (mul_nonneg (hf.pos a) (hg.pos b))
      ((hf.nonneg _ _).trans (le_max_left _ _))
  exact le_rfl

theorem inside_row (f : α → ℝ) (hg : Weight g) (A : α → γ) (B : β → γ) (a : α) :
    HasSum (inside f g A B a) (paid f g A B a) := by
  refine ((((hg.on_block B (A a)).mul_left (f a)).div_const
    (max (total f A (A a)) (total g B (A a)))).congr_fun fun b ↦ ?_)
  by_cases h : A a = B b
  · simp [inside,block,h]
  · simp [inside,block,h,Ne.symm h]

theorem inside_col (hf : Weight f) (g : β → ℝ) (A : α → γ) (B : β → γ) (b : β) :
    HasSum (fun a ↦ inside f g A B a b) (paid g f B A b) :=
  (inside_row g hf B A b).congr_fun fun a ↦ inside_flip f g A B a b

structure Allocation (μ : α → ℝ) (ν : β → ℝ) where
  left : α → ℝ
  right : β → ℝ
  flow : α → β → ℝ
  lw : Weight left
  rw : Weight right
  pos : ∀ a b, 0 ≤ flow a b
  row : ∀ a, HasSum (flow a) (μ a - left a)
  col : ∀ b, HasSum (fun a ↦ flow a b) (ν b - right b)

def start (hμ : Weight μ) (hν : Weight ν) : Allocation μ ν where
  left := μ
  right := ν
  flow := fun _ _ ↦ 0
  lw := hμ
  rw := hν
  pos := fun _ _ ↦ le_rfl
  row a := by simp
  col b := by simp

variable (R : Allocation μ ν)

def Allocation.fill (A : α → γ) (B : β → γ) : Allocation μ ν where
  left := balance R.left R.right A B
  right := balance R.right R.left B A
  flow := fun a b ↦ R.flow a b + inside R.left R.right A B a b
  lw := balance_weight R.lw R.rw A B
  rw := balance_weight R.rw R.lw B A
  pos a b := add_nonneg (R.pos a b) (inside_nonneg R.lw R.rw A B a b)
  row a := by
    convert (R.row a).add (inside_row R.left R.rw A B a) using 1
    unfold balance
    ring
  col b := by
    convert (R.col b).add (inside_col R.lw R.right A B b) using 1
    unfold balance
    ring

end
end
end PolynomialVisits.Matching
