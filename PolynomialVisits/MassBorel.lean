module

public import PolynomialVisits.MassEmbedding
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weak Borel sigma algebra agrees with evaluation measurability -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TopologicalSpace X] [BorelSpace X] in
theorem finite_measurable : Measurable (fun μ : FiniteMeasure X ↦ (μ : Measure X)) :=
  measurable_subtypeVal

omit [SecondCountableTopology X] [T2Space X] in
theorem measurable_test (g : C(X,ℝ)) :
    Measurable (fun μ : FiniteMeasure X ↦ ∫ t, g t ∂(μ : Measure X)) := by
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (test_integrable _ g)]
  exact ((Measure.measurable_lintegral g.continuous.measurable.ennreal_ofReal).comp
    finite_measurable).ennreal_toReal.sub
      ((Measure.measurable_lintegral g.continuous.neg.measurable.ennreal_ofReal).comp
        finite_measurable).ennreal_toReal

theorem massCode_measurable : Measurable (massCode (X := X)) :=
  (((Measure.measurable_coe MeasurableSet.univ).comp finite_measurable).ennreal_toNNReal).prodMk
    (Measurable.of_eval fun _ ↦ measurable_test _)

theorem mass_borel_le : borel (FiniteMeasure X) ≤ (inferInstance : MeasurableSpace (FiniteMeasure X)) := by
  have he := measurable_iff_comap_le.mp (massCode_measurable (X := X))
  rw [BorelSpace.measurable_eq (α := ℝ≥0 × (ℕ → ℝ)),← borel_comap,
    ← (mass_embedding (X := X)).isInducing.eq_induced] at he
  exact he

theorem mass_borel_ge : (inferInstance : MeasurableSpace (FiniteMeasure X)) ≤
    borel (FiniteMeasure X) := by
  change MeasurableSpace.comap (fun μ : FiniteMeasure X ↦ (μ : Measure X)) _ ≤ _
  let : MeasurableSpace (FiniteMeasure X) := borel (FiniteMeasure X)
  let : BorelSpace (FiniteMeasure X) := ⟨rfl⟩
  have h (s : Set X) (hs : IsClosed s) :
      Measurable (fun μ : FiniteMeasure X ↦ (μ : Measure X) s) := by
    refine UpperSemicontinuous.measurable (upperSemicontinuous_iff_limsup_le.mpr fun μ ↦ ?_)
    exact FiniteMeasure.limsup_measure_closed_le_of_tendsto
      (show Tendsto id (𝓝 μ) (𝓝 μ) from tendsto_id) hs
  rw [← measurable_iff_comap_le]
  exact Measurable.measure_of_isPiSystem (BorelSpace.measurable_eq.trans
    borel_eq_generateFrom_isClosed) isPiSystem_isClosed h (h _ isClosed_univ)

theorem mass_borel : BorelSpace (FiniteMeasure X) := ⟨mass_borel_ge.antisymm mass_borel_le⟩
theorem mass_countable : SecondCountableTopology (FiniteMeasure X) :=
  mass_embedding.isEmbedding.secondCountableTopology
theorem mass_metrizable : TopologicalSpace.MetrizableSpace (FiniteMeasure X) :=
  mass_embedding.isEmbedding.metrizableSpace

end Occupation

end
end
end PolynomialVisits
