module

public import PolynomialVisits.Bessel
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith

/-! # Expansion from diagonal Parseval and finite testing

One vector can be expanded as soon as its own diagonal identity is
known. There is no completeness requirement on the ambient space.
-/

namespace PolynomialVisits
open Finset Filter
open scoped InnerProductSpace Topology

@[expose] public section
noncomputable section

variable {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}

theorem orthogonal_sum_sq (hv : Orthonormal ℂ v) (c : ι → ℂ) (s : Finset ι) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm.trans ?_
  rw [hv.inner_sum, Complex.ofReal_sum]
  simp only [Complex.conj_mul', Complex.ofReal_pow]

theorem orthogonal_residual (hv : Orthonormal ℂ v) (x : E) (s : Finset ι) :
    ‖(∑ i ∈ s, ⟪v i, x⟫_ℂ • v i) - x‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), orthogonal_sum_sq hv, sum_inner]
  have he : (∑ i ∈ s, ⟪⟪v i, x⟫_ℂ • v i, x⟫_ℂ) =
      ((∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [inner_smul_left, Complex.conj_mul', Complex.ofReal_pow]
  rw [he, show RCLike.re ((∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
    (∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) from Complex.ofReal_re _]
  ring

/-- A diagonal norm identity implies the expansion against any test vector. -/
theorem expand_of_diagonal (hv : Orthonormal ℂ v) {x : E}
    (hx : HasSum (fun i ↦ ‖⟪v i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (y : E) :
    HasSum (fun i ↦ ⟪v i, y⟫_ℂ * ⟪x, v i⟫_ℂ) ⟪x,y⟫_ℂ := by
  have he : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i) atTop (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := hx
    have hh := ((tendsto_const_nhds (x := ‖x‖ ^ 2)).sub hu).sqrt
    simpa only [← orthogonal_residual hv x, Real.sqrt_sq (norm_nonneg _), sub_self,
      Real.sqrt_zero] using hh
  have hi := he.inner (𝕜 := ℂ) (tendsto_const_nhds (x := y))
  simp only [sum_inner, inner_smul_left, inner_conj_symm] at hi
  simpa only [mul_comm] using (show HasSum (fun i ↦ ⟪x, v i⟫_ℂ * ⟪v i, y⟫_ℂ) ⟪x,y⟫_ℂ from hi)

variable {κ : Type*}

/-- Test a finite expansion against unnormalized orthogonal cell indicators. -/
theorem cells_bound (hv : Orthonormal ℂ v) (c : ι → ℂ) (s : Finset ι)
    (u : κ → E) (T : Finset κ) (q : κ → ℝ)
    (hq : ∀ i ∈ T, 0 < q i) (hd : ∀ i ∈ T, ⟪u i, u i⟫_ℂ = (q i : ℂ))
    (ho : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    ∑ i ∈ T, ‖∑ a ∈ s, c a * ⟪u i, v a⟫_ℂ‖ ^ 2 / q i ≤ ∑ a ∈ s, ‖c a‖ ^ 2 := by
  have hr : ∀ i ∈ T, ∑ j ∈ T, (q j)⁻¹ * ‖⟪u i, u j⟫_ℂ‖ ≤ 1 := by
    intro i hi
    rw [sum_eq_single_of_mem i hi]
    · rw [hd i hi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hq i hi),
        inv_mul_cancel₀ (hq i hi).ne']
    · intro j hj he
      rw [ho i hi j hj he.symm, norm_zero, mul_zero]
  have hh := weighted_bessel (w := fun i ↦ (q i)⁻¹)
    (fun i hi ↦ (inv_pos.mpr (hq i hi)).le) zero_le_one hr (∑ a ∈ s, c a • v a)
  simpa only [one_mul, orthogonal_sum_sq hv, inner_sum, inner_smul_right,
    div_eq_inv_mul] using hh

end
end
end PolynomialVisits
