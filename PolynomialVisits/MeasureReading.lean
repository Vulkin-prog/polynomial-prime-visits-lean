module

public import PolynomialVisits.TimeMeasures
public import PolynomialVisits.RecordLaplace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounded test functions of the limiting random measures -/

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

def evalProbe (h : ι → ℝ → ℝ) (μ : ι → FiniteMeasure I) :=
  ∑ a, ∫ t : I, h a t ∂(μ a : Measure I)

theorem eval_extend (g : ι → C(I,ℝ)) : evalProbe (extendTest g) = sampleTest g := by
  ext μ
  simp [evalProbe,sampleTest,extendTest]

omit [Fintype ι] in
theorem Probe.integrable (hh : Probe h H) (a : ι) (m : FiniteMeasure I) :
    Integrable (fun t : I ↦ h a t) (m : Measure I) := by
  refine Integrable.of_bound ((hh.measurable a).comp measurable_subtypeVal).aestronglyMeasurable H ?_
  exact Eventually.of_forall fun t ↦ by
    have he := hh.range a _ t.2
    exact (Real.norm_of_nonneg he.1).trans_le he.2

include hh in
theorem eval_nonneg (μ : ι → FiniteMeasure I) : 0 ≤ evalProbe h μ :=
  sum_nonneg fun a _ ↦ integral_nonneg fun t ↦ (hh.range a t t.2).1

include hh in
theorem eval_measurable : Measurable (evalProbe h) := by
  refine Finset.measurable_fun_sum _ fun a _ ↦ ?_
  have he : Measurable (fun t : I ↦ h a t) := (hh.measurable a).comp measurable_subtypeVal
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hh.integrable a _)]
  have hm : Measurable (fun m : ι → FiniteMeasure I ↦ (m a : Measure I)) :=
    finite_measurable.comp (measurable_pi_apply a)
  exact ((Measure.measurable_lintegral he.ennreal_ofReal).comp hm).ennreal_toReal.sub
    ((Measure.measurable_lintegral he.neg.ennreal_ofReal).comp hm).ennreal_toReal

include hh in
theorem eval_mono (hy : Probe y z) (hle : ∀ a, ∀ t ∈ Set.Icc (0:ℝ) 1, h a t ≤ y a t)
    (μ : ι → FiniteMeasure I) : evalProbe h μ ≤ evalProbe y μ :=
  sum_le_sum fun a _ ↦ integral_mono (hh.integrable _ _) (hy.integrable _ _)
    (fun t ↦ hle a t t.2)

include hh in
theorem eval_add (hy : Probe y z) (μ : ι → FiniteMeasure I) :
    evalProbe (h+y) μ = evalProbe h μ + evalProbe y μ := by
  rw [evalProbe,evalProbe,evalProbe,← sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ integral_add (hh.integrable a _) (hy.integrable a _)

theorem eval_scale (h : ι → ℝ → ℝ) (r : ℝ) (μ : ι → FiniteMeasure I) :
    evalProbe (fun a t ↦ r * h a t) μ = r * evalProbe h μ := by
  simp only [evalProbe,integral_const_mul,mul_sum]

def KnownMoments (Q : ProbabilityMeasure (ι → FiniteMeasure I)) (c : ι → ℝ) (D : ι → ι → ℝ)
    (h : ι → ℝ → ℝ) :=
  ∀ q : ℕ, Integrable (fun μ ↦ evalProbe h μ ^ q) Q ∧
    (∫ μ, evalProbe h μ ^ q ∂(Q : Measure (ι → FiniteMeasure I))) = recordMoment c D h q

end Occupation

end
end
end PolynomialVisits
