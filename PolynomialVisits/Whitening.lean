module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real positive definite covariance matrices and dual linear changes of variables -/

namespace PolynomialVisits
open Finset Filter Real
open scoped Topology Classical

@[expose] public section
noncomputable section

open scoped MatrixOrder
open Matrix
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {V R : Matrix κ κ ℝ}

theorem whitening (h : V.PosDef) :
    ∃ R : Matrix κ κ ℝ, Rᵀ = R ∧ R * R = V ∧ R.det ≠ 0 ∧ |R.det| = √V.det := by
  let R := CFC.sqrt V
  have hh : R.IsHermitian := (CFC.sqrt_nonneg V).posSemidef.isHermitian
  have hr : R * R = V := CFC.sqrt_mul_sqrt_self V h.posSemidef.nonneg
  have hd : V.det = R.det^2 := by rw [← hr,det_mul,sq]
  have hp := h.det_pos
  exact ⟨R,isHermitian_iff_isSymm.mp hh,hr,fun he ↦ by
    rw [hd,he] at hp
    norm_num at hp,by rw [hd,sqrt_sq_eq_abs]⟩

omit [DecidableEq κ] in
theorem symmetric_pair (ht : Rᵀ = R) (x y : κ → ℝ) :
    (R *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (R *ᵥ y) := by
  rw [dotProduct_mulVec,← vecMul_transpose,ht]

omit [DecidableEq κ] in
theorem transformed_square (ht : Rᵀ = R) (he : R * R = V) (x : κ → ℝ) :
    (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ (V *ᵥ x) := by
  rw [symmetric_pair ht,mulVec_mulVec,he]

theorem transformed_pair (ht : Rᵀ = R) (hd : R.det ≠ 0) (x y : κ → ℝ) :
    (R⁻¹ *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y := by
  rw [← symmetric_pair ht,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]

theorem transformed_dual (ht : Rᵀ = R) (he : R * R = V) (x : κ → ℝ) :
    (R⁻¹ *ᵥ x) ⬝ᵥ (R⁻¹ *ᵥ x) = x ⬝ᵥ (V⁻¹ *ᵥ x) :=
  transformed_square (by rw [transpose_nonsing_inv,ht]) (by rw [← he,Matrix.mul_inv_rev]) x

end
end
end PolynomialVisits
