module

public import PolynomialVisits.ResolventLimit
public import PolynomialVisits.EnvelopeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Laplace functional of the limiting measures at discontinuous probes -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped NNReal Topology unitInterval BoundedContinuousFunction
variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {D : ι → ι → ℝ}
    {h : ι → ℝ → ℝ} {H u s t z : ℝ}

attribute [local instance] mass_borel mass_countable mass_metrizable
variable {g r : ι → C(I,ℝ)} {μ ν : ι → FiniteMeasure I}
variable {Q : ProbabilityMeasure (ι → FiniteMeasure I)} {q : ℕ} {y : ι → ℝ → ℝ}
    (hh : Probe h H)
variable (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) {f : ℕ → ι → C(I,ℝ)}

include hh in
theorem KnownMoments.array (hk : KnownMoments Q c D h) :
    MomentArray (atTop : Filter ℕ) (fun _ ↦ Q.map (evalProbe h)) (recordCoeff c D h) := by
  have he := (eval_measurable hh).aemeasurable (μ := (Q : Measure (ι → FiniteMeasure I)))
  refine ⟨Eventually.of_forall fun _ q ↦ ?_,Eventually.of_forall fun _ ↦ ?_,fun q ↦ ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map]
    exact (integrable_map_measure (by fun_prop) he).mpr (hk q).1
  · rw [Positive,ProbabilityMeasure.toMeasure_map,ae_map_iff he measurableSet_Ici]
    exact Eventually.of_forall (eval_nonneg hh)
  · have hm : power (Q.map (evalProbe h)) q = recordMoment c D h q := by
      rw [power,ProbabilityMeasure.toMeasure_map,integral_map he (by fun_prop)]
      exact (hk q).2
    simp only [hm]
    exact tendsto_const_nhds

variable [DecidableEq ι]

include hc hh in
theorem KnownMoments.functional_eq (hd : NonnegForm D) (hb : ∀ a b, 0 ≤ D a b ∧ D a b ≤ 1)
    (hk : KnownMoments Q c D h) :
    functional Q (evalProbe h) = transform c D h := by
  have he := transform_limit hc hh hd hb (hk.array hh)
  have he' : laplace (Q.map (evalProbe h)) (-1) = transform c D h :=
    tendsto_nhds_unique tendsto_const_nhds he
  rw [← he',laplace,ProbabilityMeasure.toMeasure_map,
    integral_map (eval_measurable hh).aemeasurable (by unfold decaying; fun_prop)]
  simp [functional,decaying,abs_of_nonneg (eval_nonneg hh _)]

end Occupation

end
end
end PolynomialVisits
