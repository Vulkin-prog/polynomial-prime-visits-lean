module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted Bessel inequality for nonorthogonal families

The Schur bound on the Gram matrix controls the analysis operator and
its adjoint with the same weights. The indices need no ordering.
-/

namespace PolynomialVisits
open Finset
open scoped InnerProductSpace

@[expose] public section
noncomputable section

variable {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
  {s : Finset ι} {w : ι → ℝ} {C : ℝ} {v : ι → E}

/-- A Schur estimate with the individual phases discarded. -/
theorem gram_schur (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, ∑ j ∈ s, w j * ‖⟪v i, v j⟫_ℂ‖ ≤ C) (a : ι → ℂ) :
    ‖∑ i ∈ s, ((w i : ℂ) * a i) • v i‖ ^ 2 ≤ C * ∑ i ∈ s, w i * ‖a i‖ ^ 2 := by
  let z i := ((w i : ℂ) * a i) • v i
  let d i j := w i * ‖a i‖ ^ 2 * (w j * ‖⟪v i, v j⟫_ℂ‖)
  have he : ∀ i ∈ s, ∀ j ∈ s, 2 * ‖⟪z i, z j⟫_ℂ‖ ≤ d i j + d j i := by
    intro i hi j hj
    have wi := hw i hi
    have wj := hw j hj
    have hmul := mul_nonneg (mul_nonneg (mul_nonneg wi wj) (norm_nonneg ⟪v i, v j⟫_ℂ))
      (sq_nonneg (‖a i‖ - ‖a j‖))
    dsimp only [z, d]
    rw [inner_smul_left, inner_smul_right, norm_inner_symm (𝕜 := ℂ) (v j) (v i)]
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg wi, abs_of_nonneg wj]
    linarith
  have hd : (∑ i ∈ s, ∑ j ∈ s, d i j) ≤ C * ∑ i ∈ s, w i * ‖a i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    dsimp only [d]
    rw [← mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hr _ hi) (mul_nonneg (hw _ hi) (sq_nonneg _))
  have hs : ‖∑ i ∈ s, z i‖ ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, ‖⟪z i, z j⟫_ℂ‖ := by
    calc
      _ = ‖⟪∑ i ∈ s, z i, ∑ i ∈ s, z i⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      _ ≤ _ := by
        rw [sum_inner]
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
        rw [inner_sum]
        exact norm_sum_le _ _
  have hb := sum_le_sum (s := s) fun i hi ↦ sum_le_sum (s := s) (he i hi)
  simp only [← mul_sum, sum_add_distrib] at hb
  have hc : (∑ i ∈ s, ∑ j ∈ s, d j i) = ∑ i ∈ s, ∑ j ∈ s, d i j := sum_comm
  change ‖∑ i ∈ s, z i‖ ^ 2 ≤ _
  linarith

/-- Duality. Zero individual weights are allowed. -/
theorem weighted_bessel (hw : ∀ i ∈ s, 0 ≤ w i) (hC : 0 ≤ C)
    (hr : ∀ i ∈ s, ∑ j ∈ s, w j * ‖⟪v i, v j⟫_ℂ‖ ≤ C) (x : E) :
    ∑ i ∈ s, w i * ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  let B := ∑ i ∈ s, w i * ‖⟪v i, x⟫_ℂ‖ ^ 2
  obtain hB | hB := le_or_gt B 0
  · exact hB.trans (mul_nonneg hC (sq_nonneg _))
  let y := ∑ i ∈ s, ((w i : ℂ) * ⟪v i, x⟫_ℂ) • v i
  have he : ⟪y, x⟫_ℂ = (B : ℂ) := by
    unfold y B
    rw [sum_inner, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul',
      Complex.ofReal_mul, Complex.ofReal_pow]
  have hs : B ≤ ‖y‖ * ‖x‖ := by
    simpa only [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
      using norm_inner_le_norm (𝕜 := ℂ) y x
  have hg : ‖y‖ ^ 2 ≤ C * B := gram_schur hw hr (fun i ↦ ⟪v i, x⟫_ℂ)
  change B ≤ _
  apply le_of_mul_le_mul_left _ hB
  calc
    B * B = B ^ 2 := by ring
    _ ≤ (‖y‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hB.le hs _
    _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
    _ ≤ C * B * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hg (sq_nonneg _)
    _ = B * (C * ‖x‖ ^ 2) := by ring

end
end
end PolynomialVisits
