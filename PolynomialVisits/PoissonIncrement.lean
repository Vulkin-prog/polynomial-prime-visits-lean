module

public import PolynomialVisits.Counts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The missing increment law follows from the two marginals by cancellation -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r s : ℝ≥0} {X Y : Ω → ℕ}

/-- Cancellation after pushing the laws to the real line. -/
theorem cancel_poisson {ν ρ : Measure ℕ} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (he : poissonMeasure r ∗ ν = poissonMeasure r ∗ ρ) : ν = ρ := by
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  apply Measure.ext_of_charFun
  funext t
  have hh := congrArg (Measure.map (Nat.castAddMonoidHom ℝ)) he
  rw [Measure.map_conv_addMonoidHom _ (by fun_prop),Measure.map_conv_addMonoidHom _ (by fun_prop),
    Nat.coe_castAddMonoidHom] at hh
  have hc := congrArg (fun m ↦ charFun m t) hh
  rw [charFun_conv,charFun_conv,charFun_map_cast_poissonMeasure] at hc
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hc

theorem poisson_increment (hx : HasLaw X (poissonMeasure r) μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (hz : HasLaw (X+Y) (poissonMeasure s) μ) (hr : r ≤ s) :
    HasLaw Y (poissonMeasure (s-r)) μ := by
  refine ⟨hy,cancel_poisson (r := r) ?_⟩
  rw [poissonMeasure_conv_poissonMeasure,add_tsub_cancel_of_le hr,← hx.map_eq,
    ← hi.map_add_eq_map_conv_map₀ hx.aemeasurable hy,hz.map_eq]

end
end
end PolynomialVisits
