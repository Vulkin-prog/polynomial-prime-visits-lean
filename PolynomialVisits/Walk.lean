module

public import PolynomialVisits.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Iterating the unit difference bound in the central band -/

namespace PolynomialVisits
open Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] {t : ι → ℝ≥0}
  {j : ℕ} {B : ℝ} {a : ι} {c : (ι → ℕ) → ℂ}
  {T : Finset κ} {x y : κ → ι → ℕ} {w : ι → ℤ}

private theorem neighbor [DecidableEq ι] (ht : ∀ b, 0 < (t b : ℝ)) (hx : Set.InjOn x ↑T)
    (h1 : ∀ u ∈ T, InBand t (x u)) (h2 : ∀ u ∈ T, InBand t (y u))
    (he : (∀ u ∈ T, y u = bump a (x u)) ∨ (∀ u ∈ T, x u = bump a (y u))) :
    Set.InjOn y ↑T ∧ (∀ u ∈ T, poissonWeight t (y u) ≤ 2 * poissonWeight t (x u)) ∧
      (∀ u ∈ T, poissonWeight t (x u) ≤ 2 * poissonWeight t (y u)) := by
  rcases he with he | he
  · have hh (u) (hu : u ∈ T) := weight_comparable (ht a) (x u) (he u hu ▸ h2 u hu)
    refine ⟨?_, fun u hu ↦ by rw [he u hu]; exact (hh u hu).2,
      fun u hu ↦ by rw [he u hu]; exact (hh u hu).1⟩
    intro u hu v hv e
    rw [he u hu, he v hv] at e
    exact hx hu hv (bump_injective a e)
  · have hh (u) (hu : u ∈ T) := weight_comparable (ht a) (y u) (he u hu ▸ h1 u hu)
    refine ⟨?_, fun u hu ↦ by rw [he u hu]; exact (hh u hu).1,
      fun u hu ↦ by rw [he u hu]; exact (hh u hu).2⟩
    intro u hu v hv e
    apply hx hu hv
    rw [he u hu, he v hv, e]

private theorem oriented [DecidableEq ι] (hb : SynthesisBound t) (ht : ∀ b, 0 < (t b : ℝ))
    (hx : Set.InjOn x ↑T) (hy : Set.InjOn y ↑T)
    (he : (∀ u ∈ T, y u = bump a (x u)) ∨ (∀ u ∈ T, x u = bump a (y u)))
    (hr : ∀ u ∈ T, poissonWeight t (y u) ≤ 2 * poissonWeight t (x u))
    (hr' : ∀ u ∈ T, poissonWeight t (x u) ≤ 2 * poissonWeight t (y u))
    (hj : 0 < (j : ℝ)) (hB : 0 ≤ B) (hjB : (j : ℝ) ≤ B * (t a : ℝ))
    (hc : c 0 = 0) (s : Finset (ι → ℕ)) :
    errorSq T (fun u ↦ poissonWeight t (x u))
      (fun u ↦ synthesis t c s (y u) - synthesis t c s (x u)) ≤
        (8 * B + 24) * energy j c s := by
  rcases he with he | he
  · refine (errorSq_compare (fun u _ ↦ poissonWeight_pos ht (x u))
      (fun u _ ↦ poissonWeight_pos ht (y u)) hr _).trans ?_
    rw [errorSq_symm]
    exact (mul_le_mul_of_nonneg_left (unit_difference hb ht hy hx he hr' hj hB hjB hc s)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  · exact (unit_difference hb ht hx hy he hr hj hB hjB hc s).trans
      (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _ _))

/-- The factor 8 per lattice step absorbs both the triangle inequality and
the likelihood ratio. Only the two endpoints have to lie in the band. -/
theorem finite_walk (hb : SynthesisBound t) (ht : ∀ b, 0 < (t b : ℝ))
    (hj : 0 < (j : ℝ)) (hB : 0 ≤ B) (hjB : ∀ b, (j : ℝ) ≤ B * (t b : ℝ))
    (hc : c 0 = 0) (s : Finset (ι → ℕ)) (hx : Set.InjOn x ↑T)
    (h1 : ∀ u ∈ T, InBand t (x u)) (h2 : ∀ u ∈ T, InBand t (y u))
    (hd : displacement T x y w) :
    errorSq T (fun u ↦ poissonWeight t (x u))
      (fun u ↦ synthesis t c s (y u) - synthesis t c s (x u)) ≤
        8 ^ length₁ w * ((8 * B + 24) * energy j c s) := by
  classical
  have hp := energy_nonneg j c s
  induction n : length₁ w using Nat.strong_induction_on generalizing x w with
  | ind n ih =>
    by_cases hw : w = 0
    · have he (u) (hu : u ∈ T) : x u = y u := by
        funext a
        simpa [hw] using hd u hu a
      refine le_trans (le_of_eq (errorSq_congr (g := fun _ ↦ 0)
        (fun u hu ↦ by rw [he u hu, sub_self]))) ?_
      simp only [errorSq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sum_const_zero]
      positivity
    obtain ⟨a, z, v, hv, hvd, hz, he⟩ := hd.step hw h1 h2
    obtain ⟨hi, hr, hr'⟩ := neighbor ht hx h1 hz he
    have hu := oriented hb ht hx hi he hr hr' hj hB (hjB a) hc s
    have hh := ih (length₁ v) (by omega) hi hz hvd rfl
    have hcomp := errorSq_compare (fun u _ ↦ poissonWeight_pos ht (x u))
      (fun u _ ↦ poissonWeight_pos ht (z u)) hr
      (fun u ↦ synthesis t c s (y u) - synthesis t c s (z u))
    refine (errorSq_triangle (fun u _ ↦ (poissonWeight_pos ht (x u)).le)
      (fun u ↦ synthesis t c s (y u)) (fun u ↦ synthesis t c s (z u))
      (fun u ↦ synthesis t c s (x u))).trans ?_
    have hb' : (8 * B + 24) * energy j c s ≤
        8 ^ length₁ v * ((8 * B + 24) * energy j c s) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    rw [← n, ← hv, pow_succ]
    linarith [show 0 ≤ (8 * B + 24) * energy j c s by positivity]

end
end
end PolynomialVisits
