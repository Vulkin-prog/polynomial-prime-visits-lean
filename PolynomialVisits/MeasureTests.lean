module

public import PolynomialVisits.MassBorel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A determining cone for vectors of finite measures on the unit interval -/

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

def sampleTest (g : ι → C(I,ℝ)) (μ : ι → FiniteMeasure I) :=
  ∑ a, ∫ t, g a t ∂(μ a : Measure I)

def sampleTests (ι : Type*) [Fintype ι] :=
  {f : (ι → FiniteMeasure I) → ℝ | ∃ g : ι → C(I,ℝ), (∀ a t, 0 ≤ g a t) ∧ f = sampleTest g}

def totalMass (μ : ι → FiniteMeasure I) := sampleTest 1 μ

theorem sample_continuous (g : ι → C(I,ℝ)) : Continuous (sampleTest g) :=
  continuous_finsetSum _ fun a _ ↦ (continuous_test _).comp (continuous_apply a)

theorem sample_nonneg (hg : ∀ a t, 0 ≤ g a t) (μ : ι → FiniteMeasure I) : 0 ≤ sampleTest g μ :=
  sum_nonneg fun a _ ↦ integral_nonneg (hg a)

theorem sample_add (g r : ι → C(I,ℝ)) (μ : ι → FiniteMeasure I) :
    sampleTest (g+r) μ = sampleTest g μ + sampleTest r μ := by
  rw [sampleTest,sampleTest,sampleTest,← sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ integral_add (test_integrable _ _) (test_integrable _ _)

theorem sample_total (μ : ι → FiniteMeasure I) :
    totalMass μ = ∑ a, ((μ a).mass : ℝ) := by
  simp [totalMass,sampleTest,integral_const,measureReal_def,← FiniteMeasure.ennreal_mass]

theorem total_compact (a : ℝ) (ha : 0 ≤ a) : IsCompact {μ : ι → FiniteMeasure I | totalMass μ ≤ a} := by
  have hc : Continuous (totalMass (ι := ι)) := sample_continuous 1
  refine (isCompact_univ_pi (fun _ : ι ↦ isCompact_setOfPred_finiteMeasure_le_of_compactSpace
    I ⟨a,ha⟩)).of_isClosed_subset (isClosed_le hc continuous_const) ?_
  intro μ hμ i _
  apply NNReal.coe_le_coe.mp
  rw [Set.mem_ofPred_eq,sample_total] at hμ
  exact (single_le_sum (f := fun b ↦ ((μ b).mass : ℝ)) (fun b _ ↦ by positivity)
    (mem_univ i)).trans hμ

theorem single_sample (a : ι) (f : C(I,ℝ)) (μ : ι → FiniteMeasure I) :
    sampleTest (fun b ↦ if b = a then f else 0) μ = ∫ t, f t ∂(μ a : Measure I) := by
  rw [sampleTest,sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem sample_ext (h : ∀ f ∈ sampleTests ι, f μ = f ν) : μ = ν := by
  funext a
  have hpos (f : C(I,ℝ)) (hf : ∀ t, 0 ≤ f t) :
      (∫ t, f t ∂(μ a : Measure I)) = ∫ t, f t ∂(ν a : Measure I) := by
    rw [← single_sample,← single_sample]
    refine h _ ⟨_,?_,rfl⟩
    intro b t
    split
    · exact hf t
    · exact le_rfl
  refine FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
  let p := f.toContinuousMap ⊔ 0
  let n := -f.toContinuousMap ⊔ 0
  have he (m : FiniteMeasure I) : (∫ t, f t ∂(m : Measure I)) =
      (∫ t, p t ∂(m : Measure I)) - ∫ t, n t ∂(m : Measure I) := by
    rw [← integral_sub (test_integrable m p) (test_integrable m n)]
    exact integral_congr_ae (Eventually.of_forall fun t ↦
      (max_zero_sub_max_neg_zero_eq_self (f t)).symm)
  rw [he,he,hpos p (fun _ ↦ le_max_right ..),hpos n (fun _ ↦ le_max_right ..)]

theorem sample_determines (ι : Type*) [Fintype ι] : Determines (sampleTests ι) totalMass := by
  refine ⟨?_,?_,?_,?_,⟨1,fun _ _ ↦ zero_le_one,rfl⟩,total_compact⟩
  · rintro _ ⟨g,_,rfl⟩
    exact sample_continuous g
  · rintro _ ⟨g,hg,rfl⟩
    exact sample_nonneg hg
  · rintro _ ⟨g,hg,rfl⟩ _ ⟨r,hr,rfl⟩
    exact ⟨g+r,fun a t ↦ add_nonneg (hg a t) (hr a t),funext fun μ ↦ (sample_add _ _ μ).symm⟩
  · intro μ ν hn
    by_contra! h
    exact hn (sample_ext h)

end Occupation

end
end
end PolynomialVisits
