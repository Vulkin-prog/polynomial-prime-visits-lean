module

public import PolynomialVisits.VectorTests
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weak topology on finite measures over a compact second-countable space -/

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

omit [T2Space X] [SecondCountableTopology X] in
theorem test_integrable (μ : FiniteMeasure X) (g : C(X,ℝ)) :
    Integrable g (μ : Measure X) :=
  g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [T2Space X] [SecondCountableTopology X] in
theorem continuous_test (g : C(X,ℝ)) :
    Continuous (fun μ : FiniteMeasure X ↦ ∫ t, g t ∂(μ : Measure X)) :=
  FiniteMeasure.continuous_integral (BoundedContinuousFunction.mkOfCompact g)

omit [T2Space X] [SecondCountableTopology X] in
theorem continuous_against (μ : FiniteMeasure X) :
    Continuous (fun g : C(X,ℝ) ↦ ∫ t, g t ∂(μ : Measure X)) := by
  let L : C(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ t, g t ∂(μ : Measure X)
      map_add' := fun g h ↦ integral_add (test_integrable μ g) (test_integrable μ h)
      map_smul' := fun r g ↦ integral_const_mul r _ }
  have hb (g : C(X,ℝ)) : ‖L g‖ ≤ (μ : Measure X).real Set.univ * ‖g‖ := by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
  exact (L.mkContinuous _ hb).continuous

def massCode (μ : FiniteMeasure X) : ℝ≥0 × (ℕ → ℝ) :=
  (μ.mass,fun n ↦ ∫ t, TopologicalSpace.denseSeq C(X,ℝ) n t ∂(μ : Measure X))

theorem massCode_continuous : Continuous (massCode (X := X)) :=
  FiniteMeasure.continuous_mass.prodMk (continuous_pi fun _ ↦ continuous_test _)

theorem massCode_injective : Function.Injective (massCode (X := X)) := by
  intro μ ν e
  have he := (TopologicalSpace.denseRange_denseSeq C(X,ℝ)).equalizer
    (continuous_against μ) (continuous_against ν) (congrArg Prod.snd e)
  exact FiniteMeasure.ext_of_forall_integral_eq fun g ↦ congrFun he g.toContinuousMap

theorem massCode_proper : IsProperMap (massCode (X := X)) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨massCode_continuous,?_⟩
  intro K hk
  obtain ⟨M,hM⟩ := (hk.image continuous_fst).bddAbove
  refine (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X M).of_isClosed_subset
    (hk.isClosed.preimage massCode_continuous) ?_
  exact fun μ hμ ↦ hM (Set.mem_image_of_mem Prod.fst hμ)

theorem mass_embedding : Topology.IsClosedEmbedding (massCode (X := X)) :=
  .of_continuous_injective_isClosedMap massCode_continuous massCode_injective massCode_proper.isClosedMap

end Occupation

end
end
end PolynomialVisits
