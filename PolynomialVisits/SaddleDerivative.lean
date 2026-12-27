module

public import PolynomialVisits.BoxWeights
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limiting log transform, its gradient and its Hessian -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

variable {τ w₀ d₀ C₀ : ℝ} {costs : I → ℝ} {T : Finset ℕ}
    {l : κ → (Σ i, J i) → ℤ}


variable [DecidableEq κ] (hl : Lifts φ l)
variable {K : Set (κ → ℝ)} {k k' : κ → ℤ} {V₀ C E U x₀ : ℝ}
open Matrix

def pressure (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :=
  ∑ i, slopes P i * (exp (angle φ y i)-1)

def dualAt (x : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ x ⬝ᵥ v
      map_add' := fun _ _ ↦ dotProduct_add ..
      map_smul' := fun _ _ ↦ dotProduct_smul .. }

omit [DecidableEq κ] in
theorem pressure_deriv (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (y : κ → ℝ) : HasStrictFDerivAt (pressure P φ) (dualAt (velocity P φ y)) y := by
  let g (i : Σ i, J i) := dualAt (toRealVec (φ (stepAt i)))
  have he := HasStrictFDerivAt.sum (u := univ) (A := fun i z ↦
    slopes P i * (exp (g i z)-1)) (x := y)
    (fun i _ ↦ (((g i).hasStrictFDerivAt.exp.sub_const 1).const_mul (slopes P i)))
  have hh : pressure P φ =
      ∑ i, (fun z ↦ slopes P i * (exp (g i z)-1)) := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [hh]
  refine he.congr_fderiv ?_
  ext x
  change _ = realImage φ (shifted P (angle φ y)) ⬝ᵥ x
  rw [angle_dot]
  simp
  exact sum_congr rfl fun i _ ↦ (mul_assoc ..).symm

omit [DecidableEq κ] in
theorem velocity_deriv (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (y : κ → ℝ) : HasStrictFDerivAt (velocity P φ)
      (LinearMap.toContinuousLinearMap (curvature P φ y).mulVecLin) y := by
  let v (i : Σ i, J i) := toRealVec (φ (stepAt i))
  let g (i : Σ i, J i) := dualAt (v i)
  have he := HasStrictFDerivAt.sum (u := univ) (A := fun i z ↦
    (slopes P i * exp (g i z)) • v i) (x := y)
    (fun i _ ↦ (((g i).hasStrictFDerivAt.exp.const_mul (slopes P i)).smul_const (v i)))
  have hh : velocity P φ =
      ∑ i, (fun z ↦ (slopes P i * exp (g i z)) • v i) := by
    funext z b
    rw [Finset.sum_apply,Finset.sum_apply]
    rfl
  rw [hh]
  refine he.congr_fderiv ?_
  ext x a
  change _ = (curvature P φ y *ᵥ x) a
  simp [Finset.sum_apply]
  change ∑ i, slopes P i * (exp (angle φ y i) * angle φ x i) *
    (φ (stepAt i) a:ℝ) = _
  simp only [curvature,diffusion,mulVec,dotProduct,Matrix.of_apply,sum_mul,angle,toRealVec,
    shifted,mul_sum]
  rw [sum_comm (s := univ (α := κ))]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

end Blocks

end
end
end PolynomialVisits
