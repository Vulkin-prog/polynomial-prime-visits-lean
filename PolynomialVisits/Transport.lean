module

public import PolynomialVisits.Score
import Mathlib.Tactic.Linarith

/-! # Peeling off the last step of a Poisson translation -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {t : ι → ℝ≥0}
  {j : ℕ} {B : ℝ} {a : ι} {T : Finset κ} {x y : κ → ι → ℕ} {w : ι → ℤ}

omit [DecidableEq ι] [Fintype ι] in
theorem displacement.symm (hd : displacement T x y w) : displacement T y x (-w) := by
  intro u hu a
  rw [Pi.neg_apply, ← hd u hu a]
  ring

/-- Here w is the displacement from x to y. Hence the plus sign. -/
def residual (t : ι → ℝ≥0) (w : ι → ℤ) (x y : ι → ℕ) :=
  (poissonWeight t y : ℂ) - poissonWeight t x + ∑ a, (w a : ℂ) * poissonScore t a x

/-- Increment in the positive direction of the count lattice. -/
theorem residual_add (ht : 0 < (t a : ℝ)) (v : ι → ℤ)
    (x z : ι → ℕ) (hw : ∀ i, (x i : ℤ) + w i = bump a z i)
    (hv : ∀ i, (x i : ℤ) + v i = z i) :
    residual t w x (bump a z) - residual t v x z =
      poissonScore t a x - poissonScore t a (bump a z) := by
  have he (i) : (w i : ℂ) - v i = if i = a then 1 else 0 := by
    have hu := hw i
    have hd := hv i
    split
    · subst i
      rw [bump_same, Nat.cast_add, Nat.cast_one] at hu
      exact_mod_cast (show w a - v a = 1 by omega)
    · rename_i h
      rw [bump_other h] at hu
      exact_mod_cast (show w i - v i = 0 by omega)
  have he' : (∑ i, (w i : ℂ) * poissonScore t i x) - ∑ i, (v i : ℂ) * poissonScore t i x = poissonScore t a x := by
    simp_rw [← sum_sub_distrib, ← sub_mul, he]
    simp
  unfold residual
  rw [score_bump ht]
  rw [show (∑ i, (w i : ℂ) * poissonScore t i x) = _ from sub_eq_iff_eq_add.mp he']
  ring

theorem last_increment (ht : ∀ b, 0 < (t b : ℝ)) (hj : 0 < (j : ℝ)) (hB : 0 ≤ B)
    (hjB : ∀ b, (j : ℝ) ≤ B * (t b : ℝ))
    (hx : Set.InjOn x ↑T) (h1 : ∀ u ∈ T, InBand t (x u))
    (h2 : ∀ u ∈ T, InBand t (y u)) (hd : displacement T x y w)
    {z : κ → ι → ℕ} {v : ι → ℤ}
    (hz : ∀ u ∈ T, InBand t (z u)) (hv : displacement T x z v)
    (hl : length₁ v ≤ length₁ w)
    (he : (∀ u ∈ T, z u = bump a (y u)) ∨ (∀ u ∈ T, y u = bump a (z u))) :
    errorSq T (fun u ↦ poissonWeight t (x u))
      (fun u ↦ residual t w (x u) (y u) - residual t v (x u) (z u)) ≤
        8 ^ length₁ w * ((8 * B + 24) * (B / j^2)) := by
  rcases he with he | he
  · have hh (u) (hu : u ∈ T) := residual_add (ht a) (w := v) w (x u) (y u)
      (by rw [← he u hu]; exact hv u hu) (hd u hu)
    rw [errorSq_symm]
    refine le_trans (le_of_eq (errorSq_congr
      (g := fun u ↦ poissonScore t a (x u) - poissonScore t a (z u))
      (fun u hu ↦ by rw [he u hu]; exact hh u hu))) ?_
    rw [errorSq_symm]
    exact (score_walk ht hj hB hjB hx h1 hz hv a).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity))
  · have hh (u) (hu : u ∈ T) := residual_add (ht a) (w := w) v (x u) (z u)
      (by rw [← he u hu]; exact hd u hu) (hv u hu)
    refine le_trans (le_of_eq (errorSq_congr
      (g := fun u ↦ poissonScore t a (x u) - poissonScore t a (y u))
      (fun u hu ↦ by rw [he u hu]; exact hh u hu))) ?_
    rw [errorSq_symm]
    exact score_walk ht hj hB hjB hx h1 h2 hd a

/-- The order-two error bound on an arbitrary family of cells.
The weight at the starting point stays fixed during the induction. -/
theorem second_walk (ht : ∀ b, 0 < (t b : ℝ)) (hj : 0 < (j : ℝ)) (hB : 0 ≤ B)
    (hjB : ∀ b, (j : ℝ) ≤ B * (t b : ℝ))
    (hx : Set.InjOn x ↑T) (h1 : ∀ u ∈ T, InBand t (x u))
    (h2 : ∀ u ∈ T, InBand t (y u)) (hd : displacement T x y w) :
    errorSq T (fun u ↦ poissonWeight t (x u)) (fun u ↦ residual t w (x u) (y u)) ≤
      3 * 8 ^ length₁ w * ((8 * B + 24) * (B / j^2)) := by
  induction n : length₁ w using Nat.strong_induction_on generalizing y w with
  | ind n ih =>
    by_cases hw : w = 0
    · have he (u) (hu : u ∈ T) : x u = y u := by
        funext a
        simpa [hw] using hd u hu a
      refine le_trans (le_of_eq (errorSq_congr (g := fun _ ↦ 0)
        (fun u hu ↦ by simp [residual, hw, he u hu]))) ?_
      simp only [errorSq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sum_const_zero]
      positivity
    obtain ⟨a,z,v,hv,hvd,hz,he⟩ := hd.symm.step (neg_ne_zero.mpr hw) h2 h1
    rw [length₁_neg] at hv
    have hh := ih (length₁ (-v)) (by rw [length₁_neg]; omega) hz hvd.symm rfl
    have hm := last_increment ht hj hB hjB hx h1 h2 hd hz hvd.symm
      (by rw [length₁_neg]; omega) he
    have hu := errorSq_add (fun u _ ↦ (poissonWeight_pos ht (x u)).le) (T := T)
      (fun u ↦ residual t w (x u) (y u) - residual t (-v) (x u) (z u))
      (fun u ↦ residual t (-v) (x u) (z u))
    simp only [sub_add_cancel] at hu
    refine hu.trans ?_
    rw [length₁_neg] at hh
    rw [← hv, pow_succ] at hm
    rw [← n, ← hv, pow_succ]
    linarith [show 0 ≤ 8 ^ length₁ v * ((8 * B + 24) * (B / j^2)) by positivity]

end
end
end PolynomialVisits
