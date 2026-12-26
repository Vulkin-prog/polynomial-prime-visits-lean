module

public import PolynomialVisits.AlternatingBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-product form of the lower and upper sieve inequalities -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α ι : Type*} [Fintype ι] {B : ι → Finset α}
  {m : ι → ℕ} {x : α → ℝ}

def allBlocks (B : ι → Finset α) (m : ι → ℕ) (b : Bool) (x : α → ℝ) :=
  ∏ i, block (B i) x (m i) b

def survival (B : ι → Finset α) (x : α → ℝ) := ∏ i, avoid (B i) x

omit [Fintype ι] in
theorem prod_reflect (S : Finset ι) {a b c : ι → ℝ}
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ 2*b i ≤ a i + c i) :
    0 ≤ ∏ i ∈ S, a i ∧ (∏ i ∈ S, a i) ≤ (∏ i ∈ S, b i) ∧
      2 * (∏ i ∈ S, b i) ≤ (∏ i ∈ S, a i) + (∏ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    obtain ⟨ha,hb,hc⟩ := h i
    obtain ⟨h₁,h₂,h₃⟩ := ih
    have hc' : (∏ i ∈ S, a i) ≤ ∏ i ∈ S, c i := by linarith
    refine ⟨mul_nonneg ha h₁,mul_le_mul hb h₂ h₁ (ha.trans hb),?_⟩
    linarith only [mul_le_mul_of_nonneg_left h₃ (ha.trans hb),
      mul_le_mul_of_nonneg_right hc (h₁.trans hc'),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc')]

theorem two_products (m : ι → ℕ) (hx : ∀ i, ∀ p ∈ B i, x p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ survival B x ∧ survival B x ≤ allBlocks B m false x ∧
    2 * allBlocks B m false x ≤ survival B x + allBlocks B m true x := by
  refine prod_reflect (a := fun i ↦ avoid (B i) x) (b := fun i ↦ block (B i) x (m i) false)
    (c := fun i ↦ block (B i) x (m i) true) univ fun i ↦ ?_
  rw [block_false,block_true]
  have he := even_bounds (hx i) (m i)
  exact ⟨(avoid_bounds (hx i)).1,he.1,by linarith [he.2]⟩

theorem survival_eq [DecidableEq α] (hd : (Set.univ : Set ι).PairwiseDisjoint B)
    (x : α → ℝ) :
    survival B x = avoid (univ.biUnion B) x := by
  unfold survival avoid
  rw [prod_biUnion (by simpa using hd)]

end
end
end PolynomialVisits.Relative
