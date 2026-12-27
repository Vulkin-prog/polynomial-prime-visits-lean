module

public import PolynomialVisits.WeightedVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining all the visits at a fixed time and expanding distinct times into words -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {Ω ι E : Type*} [Fintype ι] {Y : ℕ → Ω → E}
    {q T : ℕ} {t g : Fin q → ℕ} {k : ι → ℕ → E} {w : ι → ℕ → ℝ} {H : ℝ}

def previous (b : Fin q → ι) (i : Fin q) : ι :=
  if _ : i.val = 0 then b i else b ⟨i.val-1, by omega⟩

omit [Fintype ι] in
@[simp] theorem previous_zero (b : Fin (q+1) → ι) : previous b 0 = b 0 := by simp [previous]

omit [Fintype ι] in
@[simp] theorem previous_succ (b : Fin (q+1) → ι) (i : Fin q) :
    previous b i.succ = b i.castSucc := by
  simp [previous]
  rfl

omit [Fintype ι] in
theorem prior_word [Zero E] (ht : t ∈ ordered q T) (k : ι → ℕ → E)
    (b : Fin q → ι) (i : Fin q) :
    prior (fun j ↦ k (b j) (t j)) i = startAt (k (previous b i)) (prior t i) := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    induction i using Fin.cases with
    | zero => simp [startAt]
    | succ i =>
      rw [prior_succ,prior_succ,previous_succ,startAt_pos _ ((mem_ordered.mp ht).1 _).1]

def combined (Y : ℕ → Ω → E) (k : ι → ℕ → E) (w : ι → ℕ → ℝ) (T : ℕ) (ω : Ω) :=
  ∑ a, countAt Y (k a) (w a) T ω

def weightAt (Y : ℕ → Ω → E) (k : ι → ℕ → E) (w : ι → ℕ → ℝ) (ω : Ω) (j : ℕ) :=
  ∑ a, w a j * point Y (k a) j ω

def spaced (Y : ℕ → Ω → E) (k : ι → ℕ → E) (w : ι → ℕ → ℝ) (q T : ℕ) (ω : Ω) :=
  distinctTotal (Icc 1 T) q (weightAt Y k w ω)

theorem combined_eq (Y : ℕ → Ω → E) (k : ι → ℕ → E) (w : ι → ℕ → ℝ) (T : ℕ) (ω : Ω) :
    combined Y k w T ω = ∑ j ∈ Icc 1 T, weightAt Y k w ω j :=
  sum_comm

def wordEvent (Y : ℕ → Ω → E) (k : ι → ℕ → E) (b : Fin q → ι) (t : Fin q → ℕ) :=
  {ω | ∀ i, Y (t i) ω = k (b i) (t i)}

def entry (Y : ℕ → Ω → E) (k : ι → ℕ → E) (w : ι → ℕ → ℝ) (b : Fin q → ι)
    (t : Fin q → ℕ) (ω : Ω) :=
  (∏ i, w (b i) (t i)) * (wordEvent Y k b t).indicator (1 : Ω → ℝ) ω

theorem word_expand (Y : ℕ → Ω → E) (k : ι → ℕ → E) (w : ι → ℕ → ℝ)
    (t : Fin q → ℕ) (ω : Ω) :
    ∏ i, weightAt Y k w ω (t i) = ∑ b : Fin q → ι, entry Y k w b t ω := by
  simp only [weightAt,Fintype.prod_sum]
  exact sum_congr rfl fun b _ ↦ by
    rw [prod_mul_distrib,entry]
    congr 1
    by_cases h : ω ∈ wordEvent Y k b t
    · rw [Set.indicator_of_mem h]
      change ∀ i, Y (t i) ω = k (b i) (t i) at h
      simp [point,h]
    · rw [Set.indicator_of_notMem h]
      change ¬∀ i, Y (t i) ω = k (b i) (t i) at h
      simp only [point,prod_boole,mem_univ,true_implies,ite_eq_right h]

theorem spaced_expand (Y : ℕ → Ω → E) (k : ι → ℕ → E) (w : ι → ℕ → ℝ)
    (q T : ℕ) (ω : Ω) :
    spaced Y k w q T ω =
      (q.factorial:ℝ) * ∑ b : Fin q → ι, ∑ g ∈ simplex q T, entry Y k w b (arrival g) ω := by
  rw [spaced,distinctTotal,distinct_ordered,ordered_as_gaps]
  simp_rw [word_expand]
  rw [sum_comm]

theorem weightAt_bounds (Y : ℕ → Ω → E) (k : ι → ℕ → E)
    (hw : ∀ a, ∀ j ∈ Icc 1 T, 0 ≤ w a j ∧ w a j ≤ H) (ω : Ω) {j : ℕ} (hj : j ∈ Icc 1 T) :
    0 ≤ weightAt Y k w ω j ∧ weightAt Y k w ω j ≤ Fintype.card ι * H := by
  refine ⟨sum_nonneg fun a _ ↦ mul_nonneg (hw a j hj).1 (point_nonneg ..),?_⟩
  simpa [weightAt] using sum_le_card_nsmul (univ : Finset ι) (fun a ↦ w a j * point Y (k a) j ω)
    H (fun a _ ↦ (mul_le_of_le_one_right (hw a j hj).1 (point_le ..)).trans (hw a j hj).2)

end Occupation

end
end
end PolynomialVisits
