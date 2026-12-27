module

public import PolynomialVisits.SplitResponse
public import PolynomialVisits.ProductTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restrictions to time sets with negligible boundary -/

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

structure TimeSet (s : Set ℝ) : Prop where
  measurable : MeasurableSet s
  negligible : volume (frontier s) = 0

theorem whole_time : TimeSet Set.univ := ⟨MeasurableSet.univ,by simp⟩
theorem no_time : TimeSet ∅ := ⟨MeasurableSet.empty,by simp⟩

theorem interval_time (s t : ℝ) : TimeSet (Set.Ioc s t) := by
  rcases lt_or_ge s t with h|h
  · refine ⟨measurableSet_Ioc,?_⟩
    rw [frontier_Ioc h]
    exact (Set.finite_singleton t).insert s |>.measure_zero _
  rw [Set.Ioc_eq_empty_of_le h]
  exact no_time

theorem TimeSet.local_constant {s : Set ℝ} (hs : TimeSet s) :
    ∀ᵐ t : ℝ ∂volume, s ∈ 𝓝 t ∨ sᶜ ∈ 𝓝 t := by
  have he : ∀ᵐ t : ℝ ∂volume, t ∉ frontier s := by
    simpa [ae_iff] using hs.negligible
  filter_upwards [he] with t ht
  by_cases hm : t ∈ closure s
  · exact Or.inl (mem_interior_iff_mem_nhds.mp (by
      by_contra hn
      exact ht ⟨hm,hn⟩))
  · exact Or.inr (mem_interior_iff_mem_nhds.mp (by rw [interior_compl]; exact hm))

variable {S : ι → Set ℝ} (hS : ∀ a, TimeSet (S a))

def restrictTest (S : ι → Set ℝ) (h : ι → ℝ → ℝ) (a : ι) := (S a).indicator (h a)

omit [Fintype ι] in
include hS hh in
theorem restricted_probe : Probe (restrictTest S h) H := by
  refine ⟨hh.size,fun a ↦ (hh.measurable a).indicator (hS a).measurable,?_,?_⟩
  · intro a t ht
    rw [restrictTest,Set.indicator]
    split
    · exact hh.range _ _ ht
    · exact ⟨le_rfl,hh.size⟩
  intro a
  filter_upwards [(hS a).local_constant,hh.continuous a] with t ht he hu
  rcases ht with ht|ht
  · exact (he hu).congr ((eventually_mem_set.mpr ht).mono fun _ hx ↦ (Set.indicator_of_mem hx (h a)).symm)
  · exact (continuousAt_const (y := (0:ℝ))).congr
      ((eventually_mem_set.mpr ht).mono fun r hx ↦ (Set.indicator_of_notMem (show r ∉ S a from hx) (h a)).symm)

def portion (S : ι → Set ℝ) (μ : ι → FiniteMeasure I) (a : ι) :=
  (μ a).restrict ((fun t : I ↦ (t : ℝ)) ⁻¹' S a)

omit [Fintype ι] in
include hS in
theorem portion_measurable : Measurable (portion S) := by
  refine Measurable.of_eval fun a ↦ ?_
  have he : Measurable (fun m : ι → FiniteMeasure I ↦ (m a : Measure I)) :=
    finite_measurable.comp (measurable_pi_apply a)
  have he' : Measurable (fun m : ι → FiniteMeasure I ↦
      (m a : Measure I).restrict ((fun t : I ↦ (t : ℝ)) ⁻¹' S a)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter (measurable_subtypeVal (hS a).measurable))).comp he
  exact he'.subtype_mk

include hS in
theorem portion_test (μ : ι → FiniteMeasure I) (g : ι → C(I,ℝ)) :
    sampleTest g (portion S μ) = evalProbe (restrictTest S (extendTest g)) μ := by
  refine sum_congr rfl fun a _ ↦ ?_
  change (∫ t in ((fun t : I ↦ (t : ℝ)) ⁻¹' S a), g a t ∂(μ a : Measure I)) = _
  rw [← integral_indicator (measurable_subtypeVal (hS a).measurable)]
  apply integral_congr_ae
  filter_upwards with t
  simp [restrictTest,Set.indicator,extendTest]

end Occupation

end
end
end PolynomialVisits
