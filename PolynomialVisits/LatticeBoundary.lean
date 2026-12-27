module

public import PolynomialVisits.SaddleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A boundary witness for a lattice transition in either direction -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Matching
open Matrix
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {k x y : κ → ℤ} {S : Finset (κ → ℤ)} {a b d D : ℝ}

def edge (S : Finset (κ → ℤ)) :=
  S.filter (fun k ↦ ∃ i, k + stepAt i ∉ S ∨ k - stepAt i ∉ S)

def insideRect (x y z : κ → ℤ) := ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)

omit [Fintype κ] [DecidableEq κ] in
theorem insideRect.symm (h : insideRect x y k) : insideRect y x k := by
  intro i
  rw [min_comm,max_comm]
  exact h i

omit [Fintype κ] [DecidableEq κ] in
theorem insideRect.le (h : insideRect x y k) (i : κ) :
    (y i - k i).natAbs ≤ (x i - y i).natAbs := by
  have hh := h i
  omega

theorem crossing (hx : x ∈ S) (hy : y ∉ S) : ∃ k ∈ edge S, insideRect x y k := by
  let T := S.filter (insideRect x y)
  have he : T.Nonempty := ⟨x,mem_filter.mpr ⟨hx,fun _ ↦ ⟨min_le_left ..,le_max_left ..⟩⟩⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image T (fun k ↦ length₁ (y-k)) he
  obtain ⟨hk₀,hr⟩ := mem_filter.mp hk
  have hn : k ≠ y := by rintro rfl; contradiction
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨k,mem_filter.mpr ⟨hk₀,i,?_⟩,hr⟩
  have step (a : κ → ℤ) (ha : ∀ j, j ≠ i → a j = k j)
      (hm : min (k i) (y i) ≤ a i ∧ a i ≤ max (k i) (y i))
      (hs : (y i-a i).natAbs < (y i-k i).natAbs) : a ∉ S := by
    intro h
    have hh : a ∈ T := by
      refine mem_filter.mpr ⟨h,fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst j
        have := hr i
        omega
      rw [ha j hj]
      exact hr j
    have he : length₁ (y-a) < length₁ (y-k) := by
      refine sum_lt_sum (fun j _ ↦ ?_) ⟨i,mem_univ _,hs⟩
      by_cases hj : j = i
      · subst j; exact hs.le
      simp only [Pi.sub_apply,ha j hj,le_refl]
    exact (hmin a hh).not_gt he
  rcases lt_or_gt_of_ne hi with h|h
  · left
    exact step _ (fun j hj ↦ by simp [stepAt,Pi.single_eq_of_ne hj])
      (by simp [stepAt]; omega) (by simp [stepAt]; omega)
  · right
    exact step _ (fun j hj ↦ by simp [stepAt,Pi.single_eq_of_ne hj])
      (by simp [stepAt]; omega) (by simp [stepAt]; omega)

theorem crossing_either (h : ¬(x ∈ S ↔ y ∈ S)) : ∃ k ∈ edge S, insideRect x y k := by
  by_cases hx : x ∈ S
  · exact crossing hx fun hy ↦ h (iff_of_true hx hy)
  have hy : y ∈ S := by by_contra hn; exact h (iff_of_false hx hn)
  obtain ⟨k,hk,hr⟩ := crossing hy hx
  exact ⟨k,hk,hr.symm⟩

end Matching

end
end
end PolynomialVisits
