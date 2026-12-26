module

public import PolynomialVisits.GaussianMatrix
public import PolynomialVisits.PoissonBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The dual map and the positive definite covariance of a surjective projection -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Matrix
open Complex (I)
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ} {b : ι → ℝ} {x y : κ → ℝ}
  {t : ι → ℝ≥0} {u B D : ℝ} {k : κ → ℤ}

def angle (φ : (ι → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (i : ι) :=
  toRealVec (φ (stepAt i)) ⬝ᵥ y

def diffusion (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a c ↦ ∑ i, b i * (φ (stepAt i) a:ℝ) * (φ (stepAt i) c:ℝ)

omit [Fintype ι] [DecidableEq κ] in
theorem angle_scale (φ : (ι → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (s : ℝ) (i : ι) :
    angle φ (s • y) i = s * angle φ y i := by
  rw [angle,angle,dotProduct_smul,smul_eq_mul]

omit [DecidableEq κ] in
theorem angle_dot (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (y : κ → ℝ) :
    realImage φ b ⬝ᵥ y = ∑ i, b i * angle φ y i := by
  simp only [dotProduct,realImage,angle,toRealVec,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

theorem Lifts.represent (hl : Lifts φ l) (y : κ → ℝ) (a : κ) :
    ∑ i, (l a i:ℝ) * angle φ y i = y a := by
  have he := angle_dot φ (toRealVec (l a)) y
  rw [realImage_int,hl a] at he
  refine he.symm.trans ?_
  rw [dotProduct,sum_eq_single a]
  · simp [toRealVec]
  · intro j _ hj
    simp [toRealVec,Pi.single_eq_of_ne hj]
  · simp

omit [DecidableEq κ] in
theorem diffusion_form (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (y : κ → ℝ) :
    y ⬝ᵥ (diffusion φ b *ᵥ y) = ∑ i, b i * (angle φ y i)^2 := by
  have he : diffusion φ b *ᵥ y = realImage φ (fun i ↦ b i * angle φ y i) := by
    funext a
    simp only [Matrix.mulVec,dotProduct,diffusion,Matrix.of_apply,realImage,angle,toRealVec,
      sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [he,dotProduct_comm,angle_dot]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem diffusion_pos (hφ : Function.Surjective φ) (hb : ∀ i, 1 ≤ b i) :
    (diffusion φ b).PosDef := by
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  apply PosDef.of_dotProduct_mulVec_pos
  · apply isHermitian_iff_isSymm.mpr
    ext a c
    simp only [Matrix.transpose_apply,diffusion,Matrix.of_apply]
    exact sum_congr rfl fun _ _ ↦ by ring
  intro y hy
  rw [star_trivial,diffusion_form]
  apply sum_pos'
  · exact fun i _ ↦ mul_nonneg (zero_le_one.trans (hb i)) (sq_nonneg _)
  have he : ∃ i, angle φ y i ≠ 0 := by
    by_contra! h
    apply hy
    funext a
    simpa [h] using (hl.represent y a).symm
  obtain ⟨i,hi⟩ := he
  exact ⟨i,mem_univ _,mul_pos (zero_lt_one.trans_le (hb i)) (sq_pos_of_ne_zero hi)⟩

end
end
end PolynomialVisits
