module

public import PolynomialVisits.GridMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The linear change of a Poisson density -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t u : ι → ℝ≥0} {f g : (ι → ℕ) → ℝ} {a b : ℝ}

def tangent (t : ι → ℝ≥0) (w : ι → ℝ) (x : ι → ℕ) :=
  ∑ i, w i * ((x i:ℝ) / t i - 1)

def displacementRate (t u : ι → ℝ≥0) := fun i ↦ (u i:ℝ) - t i

def sharpCost (t : ι → ℝ≥0) (w : ι → ℝ) := ∑ i, w i ^ 2 / t i

theorem sharpCost_nonneg (t : ι → ℝ≥0) (w : ι → ℝ) : 0 ≤ sharpCost t w := by
  unfold sharpCost
  positivity

theorem tangent_bump [DecidableEq ι] (t : ι → ℝ≥0) (w : ι → ℝ) (x : ι → ℕ) (i : ι) :
    tangent t w (bump i x) = tangent t w x + w i / t i := by
  unfold tangent
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j ↦ w j * ((x j:ℝ) / t j - 1))
    (mem_univ i), add_assoc]
  congr 1
  · exact sum_congr rfl fun j hj ↦ by rw [bump_other (mem_erase.mp hj).1]
  · rw [bump_same, Nat.cast_add, Nat.cast_one]
    ring

namespace GridMean

theorem linear (t u : ι → ℝ≥0) (w : ι → ℝ) :
    GridMean u (tangent t w) (∑ i, w i * ((u i:ℝ)/t i-1)) := by
  refine sum (F := fun i x ↦ w i * ((x i:ℝ)/t i-1)) fun i _ ↦ ?_
  refine mul (w i) ((sub (mul (t i:ℝ)⁻¹ (coord u i)) (const u 1)).congr ?_ ?_)
  · intro x
    ring
  · ring

theorem centered (ht : ∀ i, 0 < (t i:ℝ)) (w : ι → ℝ) :
    GridMean t (tangent t w) 0 :=
  (linear t t w).congr (fun _ ↦ rfl) (by simp [div_self (ht _).ne'])

theorem shifted (ht : ∀ i, 0 < (t i:ℝ)) (u : ι → ℝ≥0) :
    GridMean u (tangent t (displacementRate t u)) (sharpCost t (displacementRate t u)) := by
  refine (linear t u _).congr (fun _ ↦ rfl) (sum_congr rfl fun i _ ↦ ?_)
  have := ht i
  simp only [displacementRate]
  field_simp

theorem moment (ht : ∀ i, 0 < (t i:ℝ)) (w : ι → ℝ) (i : ι) :
    GridMean t (fun x ↦ x i * tangent t w x) (w i) := by
  classical
  have hc : GridMean t (fun x ↦ tangent t w (bump i x)) (w i / t i) :=
    ((centered ht w).add (const t (w i / t i))).congr (fun x ↦ tangent_bump _ _ _ _)
      (zero_add _).symm
  exact (size_bias (f := tangent t w) i hc).congr (fun _ ↦ rfl)
    (mul_div_cancel₀ _ (ht i).ne').symm

theorem square (ht : ∀ i, 0 < (t i:ℝ)) (w : ι → ℝ) :
    GridMean t (fun x ↦ tangent t w x ^ 2) (sharpCost t w) := by
  let F (i : ι) (x : ι → ℕ) := w i * ((x i:ℝ)/t i-1) * tangent t w x
  have h (i : ι) : GridMean t (F i) (w i ^ 2 / t i) := by
    refine (mul (w i) (sub (mul (t i:ℝ)⁻¹ (moment ht w i)) (centered ht w))).congr ?_ ?_
    · intro x
      unfold F
      ring
    · ring
  refine (sum (s := univ) (F := F) (fun i _ ↦ h i)).congr ?_ rfl
  intro x
  rw [sq]
  exact sum_mul (s := univ) (f := fun i ↦ w i * ((x i:ℝ)/t i-1)) (a := tangent t w x)

end GridMean

end
end
end PolynomialVisits
