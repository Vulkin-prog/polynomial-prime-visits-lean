module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extracting a mixed product using only nonnegative linear combinations -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
variable {J : Type*} [Fintype J] [DecidableEq J] {s : Finset J} {x : J → ℝ} {w : J → J}

def omitted (w : J → J) := univ.filter (fun j ↦ j ∉ Set.range w)

def mask (s : Finset J) (x : J → ℝ) (i : J) := if i ∈ s then 0 else x i

theorem mask_word (s : Finset J) (x : J → ℝ) (w : J → J) :
    (∏ i, mask s x (w i)) = if s ⊆ omitted w then ∏ i, x (w i) else 0 := by
  split
  next h =>
    refine prod_congr rfl fun i _ ↦ ite_eq_right ?_
    intro hi
    exact (mem_filter.mp (h hi)).2 (Set.mem_range_self i)
  next h =>
    obtain ⟨j,hj,hj'⟩ := not_subset.mp h
    obtain ⟨i,rfl⟩ : j ∈ Set.range w := by simpa [omitted] using hj'
    exact prod_eq_zero (mem_univ i) (ite_eq_left hj)

omit [Fintype J] in
theorem powerset_balance (s : Finset J) :
    (∑ t ∈ s.powerset, (-1:ℝ)^t.card) = if s = ∅ then 1 else 0 := by
  have he := prod_one_add (f := fun _ : J ↦ (-1:ℝ)) s
  simpa [zero_pow_eq,card_eq_zero] using he.symm

theorem omitted_empty (w : J → J) : omitted w = ∅ ↔ Function.Surjective w := by
  simp [omitted,filter_eq_empty_iff,Function.Surjective,Set.mem_range]

theorem signed_mask (x : J → ℝ) (w : J → J) :
    (∑ s ∈ (univ : Finset J).powerset, (-1:ℝ)^s.card * ∏ i, mask s x (w i)) =
      if Function.Surjective w then ∏ i, x i else 0 := by
  have he : (univ : Finset J).powerset.filter (fun s ↦ s ⊆ omitted w) = (omitted w).powerset := by
    ext s; simp
  simp_rw [mask_word,mul_ite_zero]
  rw [← sum_filter,he,← sum_mul,powerset_balance]
  simp only [omitted_empty]
  split
  next h =>
    rw [one_mul]
    exact Equiv.prod_comp (Equiv.ofBijective w ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨h,rfl⟩)) x
  rw [zero_mul]

theorem full_words (J : Type*) [Fintype J] [DecidableEq J] :
    (univ.filter (fun w : J → J ↦ Function.Surjective w)).card = (Fintype.card J).factorial := by
  let e : {w : J → J // Function.Surjective w} ≃ Equiv.Perm J :=
    { toFun := fun w ↦ Equiv.ofBijective w.1
        ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨w.2,rfl⟩)
      invFun := fun e ↦ ⟨e,e.surjective⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e,Fintype.card_perm]

theorem mask_power (s : Finset J) (x : J → ℝ) :
    (∑ i, mask s x i)^Fintype.card J = ∑ w : J → J, ∏ i, mask s x (w i) := by
  simpa only [prod_const,card_univ] using
    Fintype.prod_sum (κ := fun _ : J ↦ J) (fun _ i ↦ mask s x i)

/-- Polarization with the omitted coordinates carrying the alternating sign.
Only inputs to the outer sum are signed. -/
theorem product_by_powers (x : J → ℝ) :
    (∏ i, x i) = (↑(Fintype.card J).factorial : ℝ)⁻¹ *
      ∑ s ∈ (univ : Finset J).powerset, (-1:ℝ)^s.card * (∑ i, mask s x i)^Fintype.card J := by
  have he (s : Finset J) : (-1:ℝ)^s.card * (∑ i, mask s x i)^Fintype.card J =
      ∑ w : J → J, (-1:ℝ)^s.card * ∏ i, mask s x (w i) := by rw [mask_power,mul_sum]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [signed_mask]
  rw [← sum_filter,sum_const,full_words,nsmul_eq_mul,inv_mul_cancel_left₀]
  exact_mod_cast (Nat.factorial_pos _).ne'

end Occupation

end
end
end PolynomialVisits
