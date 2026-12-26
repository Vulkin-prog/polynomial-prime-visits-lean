module

public import PolynomialVisits.EventWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pushforwards, union bounds and exponential tail tests for discrete laws -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

theorem Weight.map_event (hw : Weight μ) (A : α → γ) (H : γ → Prop) :
    prob μ (fun a ↦ H (A a)) = prob (total μ A) H := by
  apply (event_partition hw (fun a ↦ H (A a)) A).unique
  refine ((hw.map A).event H).congr_fun fun c ↦ ?_
  by_cases hc : H c
  · rw [Matching.part,ite_eq_left hc,total_as_prob]
    congr 1
    ext a
    exact and_iff_right_of_imp fun h ↦ h.symm ▸ hc
  rw [Matching.part,ite_eq_right hc]
  exact prob_zero fun a ha ↦ (hc (ha.2 ▸ ha.1)).elim

theorem Weight.union_le (hw : Weight μ) {H K E : α → Prop}
    (h : ∀ a, E a → H a ∨ K a) : prob μ E ≤ prob μ H + prob μ K := by
  conv_lhs => rw [hw.split E H]
  exact add_le_add (hw.mono (fun _ he ↦ he.2))
    (hw.mono (fun a he ↦ (h a he.1).resolve_left he.2))

theorem Weight.bound (hw : Weight μ) (E : α → Prop) :
    prob μ E ≤ ∑' a, μ a := by
  refine hasSum_le (fun a ↦ ?_) (hw.event E) hw.sum.hasSum
  unfold Matching.part
  split
  · exact le_rfl
  exact hw.pos _

theorem Weight.exponential (hw : Weight μ) {w : α → ℝ} {a b : ℝ}
    (hf : ∀ V : Finset α, ∑ x ∈ V, μ x * Real.exp (w x) ≤ Real.exp a)
    {H : α → Prop} (ht : ∀ x, H x → b ≤ w x) :
    prob μ H ≤ Real.exp (a-b) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos b)]
  refine ((hw.event H).mul_right _).summable.tsum_le_of_sum_le ?_ |>.trans' (le_of_eq
    ((hw.event H).mul_right (Real.exp b)).tsum_eq.symm)
  intro V
  refine le_trans (sum_le_sum ?_) (hf V)
  intro x _
  by_cases h : H x
  · rw [Matching.part,ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ht x h)) (hw.pos x)
  rw [Matching.part,ite_eq_right h,zero_mul]
  exact mul_nonneg (hw.pos x) (Real.exp_pos _).le

end
end
end PolynomialVisits.Matching
