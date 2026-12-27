module

public import PolynomialVisits.CollisionProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fixed lattice point in the weighted theorem -/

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

open Signs
variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {u v : Σ i, J i} {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}
  {Z : Finset (I → ℕ)} {f W : (I → ℕ) → ℂ}
  {U V : ℕ → (I → ℕ) → ℕ} {a₁ a₂ : ℕ → (I → ℕ) → Bool}
  {Q R b : ℝ}

theorem test_sup (hv : (diffusion φ₁ (slopes P)).PosDef) (hf : ∀ a ∈ Z, ‖f a‖ ≤ 1) :
    BddAbove (Set.range fun y ↦ ‖gapTest P s Z L B 0 m φ₁ f j y‖^2) := by
  refine ⟨(√(j:ℝ)+Occupation.center (diffusion φ₁ (slopes P)))^2,?_⟩
  rintro _ ⟨k,rfl⟩
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [gapTest]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,Fintype.card_unit,atomScale,pow_one,abs_of_nonneg (sqrt_nonneg _)]
  have he : k = Short.plain (k ()) := funext fun ⟨⟩ ↦ rfl
  refine add_le_add (mul_le_of_le_one_right (sqrt_nonneg _) (scalarMean_le _ _ fun x hx ↦ ?_))
    (le_trans (mul_le_of_le_one_right (abs_nonneg _) (scalarMean_le _ _ hf)) ?_)
  · split
    · exact hf x hx
    simp
  rw [he];exact scalarProfile_le hv _ _

theorem LocalOn.fixed (h : LocalOn P s Z L B 0 m φ₁ S Q R)
    (hv : (diffusion φ₁ (slopes P)).PosDef) (hf : ∀ a ∈ Z, ‖f a‖ ≤ 1)
    (he : ∀ j ∈ S, 0 < j) (k : Unit → ℤ) :
    ∑ j ∈ S, ‖gapTest P s Z L B 0 m φ₁ f j k‖^2 / (j:ℝ) ≤ 2*R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.2 f hf) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [Fintype.card_unit,div_eq_inv_mul,←mul_assoc]
  have hh := harmonic_weight (he j hj)
  rw [one_div] at hh
  exact mul_le_mul hh (le_ciSup (test_sup hv hf) k) (sq_nonneg _)
    (mul_nonneg (by norm_num) (visitWeight_nonneg ..))

end Blocks

end
end
end PolynomialVisits
