module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row sums by telescoping in both directions

A step of length `h` costs at most `h` boundary values, even if the
interval is shorter than one step. The weights may depend on the row.
-/

namespace PolynomialVisits
open Finset

@[expose] public section

/-- Cancel the terms paired by an injection on a subset. -/
theorem sum_step {ι : Type*} [DecidableEq ι] {s u : Finset ι}
    (hu : u ⊆ s) (g : ι → ι) (hg : Set.InjOn g ↑u)
    (hi : u.image g ⊆ s) {h : ℕ} (hc : s.card - u.card ≤ h)
    (a f : ι → ℝ) (hf : ∀ i ∈ s, f i ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hedge : ∀ i ∈ u, a i ≤ C * (f i - f (g i)))
    (hout : ∀ i ∈ s, a i ≤ C * f i) :
    ∑ i ∈ s, a i ≤ C * h := by
  calc
    _ ≤ ∑ i ∈ s, C * (f i - if i ∈ u then f (g i) else 0) := by
      refine sum_le_sum fun i his ↦ ?_
      split
      · exact hedge _ ‹_›
      · simpa only [sub_zero] using hout i his
    _ = C * ∑ i ∈ s \ u.image g, f i := by
      rw [← mul_sum, sum_sub_distrib, sum_ite_mem s u (fun i ↦ f (g i)),
        inter_eq_right.mpr hu, ← sum_image hg, ← sum_sdiff hi, add_sub_cancel_right]
    _ ≤ C * h := by
      apply mul_le_mul_of_nonneg_left _ hC
      refine (sum_le_card_nsmul _ _ 1 fun i hi' ↦ hf i (mem_sdiff.mp hi').1).trans ?_
      rw [nsmul_eq_mul, mul_one, card_sdiff_of_subset hi, card_image_of_injOn hg]
      exact Nat.cast_le.mpr hc

/-- The two sides of a row have at most `2*h` uncancelled boundary terms. -/
theorem sum_two_sided {L M j h : ℕ} (hj : j ∈ Icc L M)
    (a f : ℕ → ℝ) (hf : ∀ i ∈ Icc L M, f i ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hout : ∀ i ∈ Icc L M, a i ≤ C * f i)
    (hleft : ∀ i, L ≤ i → i + h ≤ j → a (i+h) ≤ C * (f (i+h) - f i))
    (hright : ∀ i, j < i → i + h ≤ M → a i ≤ C * (f i - f (i+h))) :
    ∑ i ∈ Icc L M, a i ≤ 2 * (C * h) := by
  obtain ⟨hl, hm⟩ := mem_Icc.mp hj
  have ls : Icc L j ⊆ Icc L M := Icc_subset_Icc le_rfl hm
  have rs : Icc (j+1) M ⊆ Icc L M := Icc_subset_Icc (by omega) le_rfl
  have hsplit : Icc L M = Icc L j ∪ Icc (j+1) M := by
    ext i
    simp only [mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc L j) (Icc (j+1) M) := by
    simp only [disjoint_left, mem_Icc]
    omega
  rw [hsplit, sum_union hd, two_mul]
  apply add_le_add
  · apply sum_step (u := Icc (L+h) j) (Icc_subset_Icc (by omega) le_rfl)
      (fun i ↦ i - h) _ _ _ a f (fun i hi ↦ hf i (ls hi)) hC _ (fun i hi ↦ hout i (ls hi))
    · intro i hi k hk he
      simp only [mem_coe, mem_Icc] at hi hk
      dsimp at he
      omega
    · intro i hi
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      simp only [mem_Icc] at hk ⊢
      omega
    · rw [Nat.card_Icc, Nat.card_Icc]
      omega
    · intro i hi
      obtain ⟨_, _⟩ := mem_Icc.mp hi
      simpa only [Nat.sub_add_cancel (show h ≤ i by omega)] using
        hleft (i-h) (by omega) (by omega)
  · apply sum_step (u := Icc (j+1) (M-h)) (Icc_subset_Icc le_rfl (by omega))
      (fun i ↦ i + h) _ _ _ a f (fun i hi ↦ hf i (rs hi)) hC _ (fun i hi ↦ hout i (rs hi))
    · exact fun _ _ _ _ e ↦ Nat.add_right_cancel e
    · intro i hi
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      simp only [mem_Icc] at hk ⊢
      omega
    · rw [Nat.card_Icc, Nat.card_Icc]
      omega
    · intro i hi
      obtain ⟨_, _⟩ := mem_Icc.mp hi
      exact hright i (by omega) (by omega)

end
end PolynomialVisits
