module

public import PolynomialVisits.ModelVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted remainder needs no atom estimate for its ℓ¹ component -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E P K A H₀ : ℝ} {J S : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}
  {t u : ι → ℝ≥0} {g : (ι → ℤ) → ℂ}

theorem pushMass_self {X : Type*} [AddCommGroup X] (g : X → ℂ) :
    pushMass (AddMonoidHom.id X) g = g := by
  ext x
  have he : (AddMonoidHom.id X) ⁻¹' ({x} : Set X) = {x} := rfl
  change (∑' t : (AddMonoidHom.id X) ⁻¹' ({x} : Set X), g t) = g x
  rw [he]
  simp

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem zero_atoms (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (Z : ℕ → Ω → ι → ℤ) (J : Finset ℕ) :
    Atoms μ r Z J (AddMonoidHom.id (ι → ℤ)) (fun _ ↦ 0) 0 0 := by
  exact ⟨by simp,le_rfl,le_rfl,by simp,by simp⟩

variable (H : Joint μ r N U Z L M h J δ B C D)
include H

theorem Joint.shift_summable (hF : UnitTest μ F) (hj : j ∈ J) :
    Summable (shiftResidual μ r N Z F U j) :=
  (H.peak_shiftResidual (zero_atoms μ r Z J) hF hj).1

theorem Joint.residual_variation (hF : UnitTest μ F) :
    ∑ j ∈ J, variationNorm (shiftResidual μ r N Z F U j)^2 ≤
      weightedBound (Fintype.card ι) h δ B C D 0 0 := by
  simpa only [pushMass_self,lawCost,zero_mul,add_zero,variationNorm] using
    H.weighted_projection (zero_atoms μ r Z J) hF

end
end
end PolynomialVisits
