module

public import PolynomialVisits.CurveVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading exponent at which two prescribed curves differ -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q T : ℕ} {x : Fin q → ℝ} {i j : Fin q} {u v : ℝ}
variable {κ : Type*} {A : Finset ℝ} {a : ℝ} {p r s : ℝ → κ → ℝ}

/-- Include the square root in the finite set of exponents. -/
structure Powers (A : Finset ℝ) : Prop where
  half : 1/2 ∈ A
  range : ∀ a ∈ A, 0 < a ∧ a ≤ 1/2

def differenceSet (A : Finset ℝ) (p r : ℝ → κ → ℝ) :=
  insert 0 (A.filter fun a ↦ p a ≠ r a)

def separation (A : Finset ℝ) (p r : ℝ → κ → ℝ) :=
  (differenceSet A p r).max' ⟨0,mem_insert_self ..⟩

@[simp] theorem separation_self (A : Finset ℝ) (p : ℝ → κ → ℝ) : separation A p p = 0 := by
  simp [separation,differenceSet]

theorem separation_swap (A : Finset ℝ) (p r : ℝ → κ → ℝ) :
    separation A p r = separation A r p := by
  have he : differenceSet A p r = differenceSet A r p := by ext; simp [differenceSet,ne_comm]
  unfold separation
  congr 1

theorem separation_nonneg (A : Finset ℝ) (p r : ℝ → κ → ℝ) :
    0 ≤ separation A p r := le_max' _ _ (mem_insert_self ..)

theorem separation_ge (ha : a ∈ A) (hn : p a ≠ r a) : a ≤ separation A p r :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,hn⟩))

theorem separation_cases (A : Finset ℝ) (p r : ℝ → κ → ℝ) :
    separation A p r = 0 ∨ separation A p r ∈ A ∧ p (separation A p r) ≠ r (separation A p r) :=
  (mem_insert.mp (max'_mem (differenceSet A p r) ⟨0,mem_insert_self ..⟩)).imp_right mem_filter.mp

theorem Powers.separation_le (hA : Powers A) (p r : ℝ → κ → ℝ) : separation A p r ≤ 1/2 := by
  rcases separation_cases A p r with h | h
  · rw [h]; norm_num
  · exact (hA.range _ h.1).2

theorem Powers.top_change (hA : Powers A) (hn : p (1/2) ≠ r (1/2)) :
    separation A p r = 1/2 :=
  le_antisymm (hA.separation_le p r) (separation_ge hA.half hn)

theorem separation_triangle (A : Finset ℝ) (p r s : ℝ → κ → ℝ) :
    separation A p r ≤ max (separation A p s) (separation A s r) := by
  rcases separation_cases A p r with h | ⟨ha,hn⟩
  · rw [h]; exact (separation_nonneg A p s).trans (le_max_left ..)
  · by_cases he : p (separation A p r) = s (separation A p r)
    · rw [he] at hn
      exact (separation_ge ha hn).trans (le_max_right ..)
    · exact (separation_ge ha he).trans (le_max_left ..)

def curve (A : Finset ℝ) (p : ℝ → κ → ℝ) (n : ℕ) :=
  ∑ a ∈ A, ((n:ℝ)^a) • p a

theorem Powers.curve_zero (hA : Powers A) (p : ℝ → κ → ℝ) : curve A p 0 = 0 :=
  sum_eq_zero fun a ha ↦ by simp [zero_rpow (hA.range a ha).1.ne']

theorem curve_change (A : Finset ℝ) (p : ℝ → κ → ℝ) (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :
    (√(logGap T (x i):ℝ))⁻¹ • (curve A p (whenAt x i T) - curve A p (beforeAt x i T)) =
    ∑ a ∈ A, variation a x i T • p a := by
  rw [curve,curve,← sum_sub_distrib,Finset.smul_sum]
  exact sum_congr rfl fun a _ ↦ by rw [← sub_smul,smul_smul,variation,div_eq_inv_mul]

theorem curve_switch (A : Finset ℝ) (p r : ℝ → κ → ℝ) (j : ℕ) (b : ℝ) :
    b⁻¹ • (curve A p j - curve A r j) = ∑ a ∈ A, ((j:ℝ)^a / b) • (p a - r a) := by
  rw [curve,curve,← sum_sub_distrib,Finset.smul_sum]
  exact sum_congr rfl fun a _ ↦ by rw [← smul_sub,smul_smul,div_eq_inv_mul]

end Occupation

end
end
end PolynomialVisits
