module

public import PolynomialVisits.VisitRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing separate levels realizes the sum of the suprema -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {X Y : Type*} [Nonempty Y] {T : Finset X} {w : X → ℝ}
  {F : X → Y → ℝ} {C : ℝ}

/-- No attainment or bounded search range for the levels is required. -/
theorem sum_sup_bound (hp : ∀ i ∈ T, 0 < w i)
    (h : ∀ a : X → Y, ∑ i ∈ T, w i * F i (a i) ≤ C) :
    ∑ i ∈ T, w i * (⨆ y, F i y) ≤ C := by
  induction T using Finset.induction_on generalizing C with
  | empty =>
    obtain ⟨y⟩ := ‹Nonempty Y›
    simpa using h (fun _ ↦ y)
  | @insert i T hi ih =>
    rw [sum_insert hi,← le_sub_iff_add_le]
    have hw := hp i (mem_insert_self _ _)
    rw [← le_div_iff₀' hw]
    apply ciSup_le
    · intro y
      rw [le_div_iff₀' hw,le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
      refine ih (fun j hj ↦ hp j (mem_insert_of_mem hj)) ?_
      intro a
      have hh := h (Function.update a i y)
      rw [sum_insert hi,Function.update_self,add_comm,← le_sub_iff_add_le] at hh
      refine le_trans (le_of_eq ?_) hh
      refine sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

end
end
end PolynomialVisits
