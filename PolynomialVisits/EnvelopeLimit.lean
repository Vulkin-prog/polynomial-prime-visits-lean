module

public import PolynomialVisits.TimeEnvelopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuity of record moments under bounded approximations of the probes -/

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

omit [Fintype ι] in
theorem envelope_valid (g : ι → C(I,ℝ)) (hH : 0 ≤ H) (hg : ∀ a t, 0 ≤ g a t ∧ g a t ≤ H) :
    Probe (extendTest g) H :=
  ⟨hH,fun a ↦ ((g a).continuous.comp clamp_continuous).measurable,
    fun a _ _ ↦ hg a _,fun a ↦ Eventually.of_forall fun _ _ ↦
      ((g a).continuous.comp clamp_continuous).continuousAt⟩

include hc hh in
theorem envelope_moments (D : ι → ι → ℝ)
    (hb : ∀ n a t, 0 ≤ f n a t ∧ f n a t ≤ H)
    (hf : ∀ a, ∀ t ∈ Set.Ioo (0:ℝ) 1, ContinuousAt (h a) t →
      Tendsto (fun n ↦ extendTest (f n) a t) atTop (𝓝 (h a t))) (q : ℕ) :
    Tendsto (fun n ↦ recordMoment c D (extendTest (f n)) q) atTop (𝓝 (recordMoment c D h q)) := by
  have he (n : ℕ) := envelope_valid _ hh.size (hb n)
  unfold recordMoment recordCoeff
  refine Tendsto.const_mul _ (tendsto_finsetSum univ fun b _ ↦ ?_)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ H^q)
    (fun n ↦ (weight_measurable c D (he n) b).aestronglyMeasurable)
    (integrableOn_const (interior_lt_top q).ne) ?_ ?_
  · exact fun n ↦ (ae_restrict_mem (measurable_interior q)).mono fun _ hx ↦
      weight_bound hc D (he n) b hx
  filter_upwards [ae_restrict_mem (measurable_interior q),ae_restrict_of_ae (hh.at_summit b)]
    with x hx hx'
  unfold recordWeight
  exact tendsto_finsetProd univ fun i _ ↦
    (hf (b i) (summit x i) (summit_inside hx i) (hx' hx i)).mul_const _

include hc hh in
theorem lower_moments (D : ι → ι → ℝ) (q : ℕ) :
    Tendsto (fun n ↦ recordMoment c D (extendTest (hh.lo n)) q) atTop
      (𝓝 (recordMoment c D h q)) :=
  envelope_moments hh hc D hh.lo_range (fun b _ hu he ↦ (hh.envelope_limit b hu he).1) q

include hc hh in
theorem upper_moments (D : ι → ι → ℝ) (q : ℕ) :
    Tendsto (fun n ↦ recordMoment c D (extendTest (hh.hi n)) q) atTop
      (𝓝 (recordMoment c D h q)) :=
  envelope_moments hh hc D hh.hi_range (fun b _ hu he ↦ (hh.envelope_limit b hu he).2) q

include hh in
theorem lo_eval_le (n : ℕ) (μ : ι → FiniteMeasure I) :
    evalProbe (extendTest (hh.lo n)) μ ≤ evalProbe h μ := by
  refine eval_mono (envelope_valid _ hh.size (hh.lo_range n)) hh ?_ μ
  intro b t ht
  simpa only [extendTest,clamp_mem ht] using (hh.sandwich n b (clamp t)).2.1

include hh in
theorem le_hi_eval (n : ℕ) (μ : ι → FiniteMeasure I) :
    evalProbe h μ ≤ evalProbe (extendTest (hh.hi n)) μ := by
  refine eval_mono hh (envelope_valid _ hh.size (hh.hi_range n)) ?_ μ
  intro b t ht
  simpa only [extendTest,clamp_mem ht] using (hh.sandwich n b (clamp t)).2.2.1

def ContinuousMoments (Q : ProbabilityMeasure (ι → FiniteMeasure I)) (c : ι → ℝ)
    (D : ι → ι → ℝ) :=
  ∀ g : ι → C(I,ℝ), (∀ a t, 0 ≤ g a t) → KnownMoments Q c D (extendTest g)

include hh hc in
/-- Upper and lower envelopes determine every moment for a probe with only a null
set of discontinuities, regardless of its values at the endpoints. -/
theorem ContinuousMoments.extend (hk : ContinuousMoments Q c D) : KnownMoments Q c D h := by
  intro q
  have he (n : ℕ) := hk (hh.hi n) (fun a t ↦ (hh.hi_range n a t).1) q
  have hf (n : ℕ) := hk (hh.lo n) (fun a t ↦ (hh.lo_range n a t).1) q
  have hh' (n : ℕ) (μ : ι → FiniteMeasure I) :
      evalProbe h μ ^ q ≤ evalProbe (extendTest (hh.hi n)) μ ^ q :=
    pow_le_pow_left₀ (eval_nonneg hh μ) (le_hi_eval hh n μ) q
  have hi : Integrable (fun μ ↦ evalProbe h μ ^ q) Q := by
    refine (he 0).1.mono' ((eval_measurable hh).pow_const _).aestronglyMeasurable ?_
    exact Eventually.of_forall fun μ ↦ (Real.norm_of_nonneg (pow_nonneg (eval_nonneg hh μ) q)).trans_le
      (hh' 0 μ)
  refine ⟨hi,le_antisymm ?_ ?_⟩
  · apply ge_of_tendsto' (upper_moments hh hc D q)
    intro n
    rw [← (he n).2]
    exact integral_mono hi (he n).1 (hh' n)
  · apply le_of_tendsto' (lower_moments hh hc D q)
    intro n
    rw [← (hf n).2]
    exact integral_mono (hf n).1 hi fun μ ↦ pow_le_pow_left₀
      (eval_nonneg (envelope_valid _ hh.size (hh.lo_range n)) μ) (lo_eval_le hh n μ) q

end Occupation

end
end
end PolynomialVisits
