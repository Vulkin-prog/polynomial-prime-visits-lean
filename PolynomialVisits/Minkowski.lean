module

public import PolynomialVisits.RelativeError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Adding relative errors on changing sets of cells -/

namespace PolynomialVisits
open Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ J : Type*}

theorem finite_sqrt_triangle (s : Finset κ) (f g h : κ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (ht : ∀ i ∈ s, h i ≤ (√(f i) + √(g i)) ^ 2) :
    √(∑ i ∈ s, h i) ≤ √(∑ i ∈ s, f i) + √(∑ i ∈ s, g i) := by
  have hc := sum_mul_le_sqrt_mul_sqrt s (fun i ↦ √(f i)) (fun i ↦ √(g i))
  have hs : ∑ i ∈ s, √(f i) ^ 2 = ∑ i ∈ s, f i :=
    sum_congr rfl fun i hi ↦ sq_sqrt (hf i hi)
  have hs' : ∑ i ∈ s, √(g i) ^ 2 = ∑ i ∈ s, g i :=
    sum_congr rfl fun i hi ↦ sq_sqrt (hg i hi)
  rw [hs,hs'] at hc
  refine sqrt_le_iff.mpr ⟨by positivity, (sum_le_sum ht).trans ?_⟩
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  rw [hs,hs',sq_sqrt (sum_nonneg hf),sq_sqrt (sum_nonneg hg)]
  linarith

theorem finite_sqrt_add (s : Finset κ) (q : κ → ℝ) (f g : κ → ℂ) (hq : ∀ i, 0 ≤ q i) :
    √(errorSq s q (fun i ↦ f i + g i)) ≤
      √(errorSq s q f) + √(errorSq s q g) := by
  refine finite_sqrt_triangle s (fun i ↦ ‖f i‖ ^ 2 / q i) (fun i ↦ ‖g i‖ ^ 2 / q i)
    (fun i ↦ ‖f i + g i‖ ^ 2 / q i)
    (fun i _ ↦ div_nonneg (sq_nonneg _) (hq i))
    (fun i _ ↦ div_nonneg (sq_nonneg _) (hq i)) ?_
  intro i _
  rw [sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _), sqrt_div (sq_nonneg _),
    sqrt_sq (norm_nonneg _), ← add_div, div_pow, sq_sqrt (hq i)]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (hq i)

theorem multiple_triangle (s : Finset J) (t : J → Finset κ) (q : J → κ → ℝ)
    (f g : J → κ → ℂ) (hq : ∀ j i, 0 ≤ q j i) :
    √(∑ j ∈ s, errorSq (t j) (q j) (fun i ↦ f j i + g j i)) ≤
      √(∑ j ∈ s, errorSq (t j) (q j) (f j)) +
      √(∑ j ∈ s, errorSq (t j) (q j) (g j)) := by
  have hn (l : J → κ → ℂ) (j : J) : 0 ≤ errorSq (t j) (q j) (l j) :=
    sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hq j i)
  apply finite_sqrt_triangle _ _ _ _ (fun j _ ↦ hn f j) (fun j _ ↦ hn g j)
  exact fun j _ ↦ (sqrt_le_iff.mp (finite_sqrt_add (t j) (q j) (f j) (g j) (hq j))).2

theorem multiple_sum (s : Finset J) (t : J → Finset κ) (q : J → κ → ℝ)
    (W : Finset ι) (f : ι → J → κ → ℂ) (hq : ∀ j i, 0 ≤ q j i) :
    √(∑ j ∈ s, errorSq (t j) (q j) (fun i ↦ ∑ w ∈ W, f w j i)) ≤
      ∑ w ∈ W, √(∑ j ∈ s, errorSq (t j) (q j) (f w j)) := by
  induction W using Finset.induction_on with
  | empty => simp [errorSq]
  | @insert w W hw ih =>
    simp_rw [sum_insert hw]
    exact (multiple_triangle s t q (f w) (fun j i ↦ ∑ a ∈ W, f a j i) hq).trans
      (add_le_add le_rfl ih)

end
end
end PolynomialVisits
