module

public import PolynomialVisits.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A unit shift of a centered finite expansion -/

namespace PolynomialVisits
open Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] {t : ι → ℝ≥0}
  {j : ℕ} {B : ℝ} {a : ι} {c : (ι → ℕ) → ℂ}
  {s : Finset (ι → ℕ)} {T : Finset κ} {x y : κ → ι → ℕ}

/-- The box can be replaced by any family of matching cells with
the same one-sided likelihood ratio bound. -/
theorem high_difference (hb : SynthesisBound t) (ht : ∀ b, 0 < (t b : ℝ))
    (hx : Set.InjOn x ↑T) (hy : Set.InjOn y ↑T)
    (hr : ∀ u ∈ T, poissonWeight t (y u) ≤ 2 * poissonWeight t (x u))
    (hj : 0 < (j : ℝ)) (hs : ∀ α ∈ s, j < ∑ b, α b) (c : (ι → ℕ) → ℂ) :
    errorSq T (fun u ↦ poissonWeight t (x u))
      (fun u ↦ synthesis t c s (y u) - synthesis t c s (x u)) ≤ 6 * energy j c s := by
  have hp := fun u (_ : u ∈ T) ↦ poissonWeight_pos ht (x u)
  have hq := fun u (_ : u ∈ T) ↦ poissonWeight_pos ht (y u)
  have he := errorSq_compare hp hq hr (fun u ↦ synthesis t c s (y u))
  refine (errorSq_sub (fun u hu ↦ (hp u hu).le) (fun u ↦ synthesis t c s (y u))
    (fun u ↦ synthesis t c s (x u))).trans ?_
  linarith [high_expansion hb hx hj hs c, high_expansion hb hy hj hs c]

variable [DecidableEq ι]

theorem unit_difference (hb : SynthesisBound t) (ht : ∀ b, 0 < (t b : ℝ))
    (hx : Set.InjOn x ↑T) (hy : Set.InjOn y ↑T) (he : ∀ u ∈ T, x u = bump a (y u))
    (hr : ∀ u ∈ T, poissonWeight t (y u) ≤ 2 * poissonWeight t (x u))
    (hj : 0 < (j : ℝ)) (hB : 0 ≤ B) (hjB : (j : ℝ) ≤ B * (t a : ℝ))
    (hc : c 0 = 0) (s : Finset (ι → ℕ)) :
    errorSq T (fun u ↦ poissonWeight t (x u))
      (fun u ↦ synthesis t c s (y u) - synthesis t c s (x u)) ≤
        (4 * B + 12) * energy j c s := by
  let P (α : ι → ℕ) := ∑ b, α b ≤ j
  let l := s.filter P
  let q := s.filter (fun α ↦ ¬ P α)
  let d (u : Finset (ι → ℕ)) (k : κ) :=
    synthesis t c u (y k) - synthesis t c u (x k)
  have hf (z : ι → ℕ) : synthesis t c l z + synthesis t c q z = synthesis t c s z :=
    sum_filter_add_sum_filter_not s P (fun α ↦ c α * weightedPoly t α z)
  have hd : d s = fun k ↦ d l k + d q k := by
    funext k
    unfold d
    rw [← hf (y k), ← hf (x k)]
    ring
  have h1 := (low_difference (s := l) hb hx he hj (ht a) hjB hc
    (fun _ h ↦ (mem_filter.mp h).2)).trans (mul_le_mul_of_nonneg_left
      (energy_mono (s := s) (filter_subset _ _)) (by positivity))
  have h2 := (high_difference (s := q) hb ht hx hy hr hj
    (fun _ h ↦ lt_of_not_ge (mem_filter.mp h).2) c).trans (mul_le_mul_of_nonneg_left
      (energy_mono (s := s) (filter_subset _ _)) (by norm_num))
  change errorSq T _ (d s) ≤ _
  rw [hd]
  refine (errorSq_add (fun u _ ↦ (poissonWeight_pos ht (x u)).le) _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- Coordinates comparable to their means. -/
def InBand (t : ι → ℝ≥0) (x : ι → ℕ) : Prop :=
  ∀ a, (t a : ℝ) ≤ 2 * x a ∧ (x a : ℝ) ≤ 2 * t a

theorem weight_comparable (ht : 0 < (t a : ℝ)) (z : ι → ℕ) (hz : InBand t (bump a z)) :
    poissonWeight t z ≤ 2 * poissonWeight t (bump a z) ∧
    poissonWeight t (bump a z) ≤ 2 * poissonWeight t z := by
  have hh := hz a
  rw [bump_same, Nat.cast_add, Nat.cast_one] at hh
  have hp : 0 ≤ poissonWeight t (bump a z) := by
    unfold poissonWeight mass
    exact prod_nonneg fun _ _ ↦ by positivity
  have hw := weight_bump (t := t) a z
  constructor
  · apply le_of_mul_le_mul_left _ ht
    rw [← hw]
    linarith [mul_le_mul_of_nonneg_left hh.2 hp]
  · apply le_of_mul_le_mul_left _ ht
    linarith [mul_le_mul_of_nonneg_left hh.1 hp]

end
end
end PolynomialVisits
