module

public import PolynomialVisits.RecordCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The effect of appending one letter and one gap -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q : ℕ} {ι : Type*} {x : Fin q → ℝ} {u t : ℝ}
variable {D : ι → ι → ℝ} {c : ι → ℝ} {b : Fin q → ι} {a : ι}
    {h L : ι → ℝ → ℝ} {H B : ℝ}

theorem prev_cast (b : Fin q → ι) (a : ι) (i : Fin q) :
    previous (append b a) i.castSucc = previous b i := by
  by_cases he : i.val = 0
  · simp [previous,he]
  · have hh : i.val-1 < q := by omega
    simp only [previous,Fin.val_castSucc,dite_eq_right he]
    exact append_cast _ _ ⟨i.val-1,hh⟩

theorem prev_last (b : Fin (q+1) → ι) (a : ι) :
    previous (append b a) (Fin.last (q+1)) = b (Fin.last q) := by
  rw [← Fin.succ_last,previous_succ,append_cast]

theorem record_cast (x : Fin q → ℝ) (u : ℝ) (i : Fin q) :
    IsRecord (append x u) i.castSucc ↔ IsRecord x i := by
  simp only [IsRecord,append_forall (q := q),append_cast,Fin.castSucc_lt_castSucc_iff]
  simp [show ¬Fin.last q < i.castSucc from (Fin.castSucc_lt_last i).not_gt]

theorem record_last (x : Fin q → ℝ) (u : ℝ) :
    IsRecord (append x u) (Fin.last q) ↔ ∀ i, x i < u := by
  simp only [IsRecord,append_forall (q := q),append_cast,append_last]
  simp

theorem summit_cast (x : Fin q → ℝ) (u : ℝ) (i : Fin q) :
    summit (append x u) i.castSucc = summit x i := by
  apply le_antisymm
  · obtain ⟨j,hj,he⟩ := summit_at (append x u) i.castSucc
    rw [he]
    induction j using Fin.lastCases with
    | last => exact False.elim ((Fin.castSucc_lt_last i).not_ge hj)
    | cast j => rw [append_cast]; exact le_summit _ (Fin.castSucc_le_castSucc_iff.mp hj)
  · obtain ⟨j,hj,he⟩ := summit_at x i
    rw [he,← append_cast x u j]
    exact le_summit _ (Fin.castSucc_le_castSucc_iff.mpr hj)

theorem record_iff {x : Fin (q+1) → ℝ} :
    IsRecord (append x u) (Fin.last (q+1)) ↔ summit x (Fin.last q) < u := by
  rw [record_last]
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := summit_at x (Fin.last q)
    rw [hj]; exact h j
  · exact fun h i ↦ (summit_top i).trans_lt h

theorem summit_short {x : Fin (q+1) → ℝ} (hu : u ≤ summit x (Fin.last q)) :
    summit (append x u) (Fin.last (q+1)) = summit x (Fin.last q) := by
  apply le_antisymm
  · obtain ⟨j,_,he⟩ := summit_at (append x u) (Fin.last (q+1))
    rw [he]
    induction j using Fin.lastCases with
    | last => rwa [append_last]
    | cast j => rw [append_cast]; exact summit_top j
  · obtain ⟨j,_,he⟩ := summit_at x (Fin.last q)
    rw [he,← append_cast x u j]
    exact summit_top j.castSucc

theorem factor_cast (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ)
    (b : Fin q → ι) (a : ι) (x : Fin q → ℝ) (u : ℝ) (i : Fin q) :
    factor c D h (append b a) (append x u) i.castSucc = factor c D h b x i := by
  simp only [factor,gateAt,summit_cast,prev_cast,append_cast,record_cast]

theorem weight_append (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ)
    (b : Fin q → ι) (a : ι) (x : Fin q → ℝ) (u : ℝ) :
    recordWeight c D h (append b a) (append x u) =
      recordWeight c D h b x * factor c D h (append b a) (append x u) (Fin.last q) := by
  rw [recordWeight,Fin.prod_univ_castSucc]
  simp only [factor_cast,recordWeight]

end Occupation

end
end
end PolynomialVisits
