module

public import PolynomialVisits.IncrementLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conditioning on a countable observation with an independent next increment -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [AddCommGroup G] [MeasurableSpace G]
  [Countable G] [MeasurableSingletonClass G] {X Y : Ω → G}

def hitProb (μ : Measure Ω) (X : Ω → G) (x : G) := μ.real {ω | X ω = x}
def jointHit (μ : Measure Ω) (X Y : Ω → G) (x y : G) :=
  μ.real {ω | X ω = x ∧ Y ω = y}

omit [IsProbabilityMeasure μ] [AddCommGroup G] [Countable G] [MeasurableSingletonClass G] [MeasurableSpace G] in
theorem hit_nonneg (μ : Measure Ω) (X : Ω → G) (x : G) : 0 ≤ hitProb μ X x :=
  measureReal_nonneg

omit [AddCommGroup G] [Countable G] [MeasurableSingletonClass G] [MeasurableSpace G] in
theorem hit_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → G) (x : G) :
    hitProb μ X x ≤ 1 := measureReal_le_one

omit [Countable G] [IsProbabilityMeasure μ] in
theorem hit_joint (hi : IndepFun X (Y-X) μ) (x y : G) :
    jointHit μ X Y x y = hitProb μ X x * hitProb μ (Y-X) (y-x) := by
  have he : {ω | X ω = x ∧ Y ω = y} = (X ⁻¹' {x}) ∩ (Y-X) ⁻¹' {y-x} := by
    ext ω
    simp only [Set.mem_ofPred,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,Pi.sub_apply]
    exact and_congr_right fun h ↦ by rw [h,sub_left_inj]
  unfold jointHit hitProb
  rw [he,measureReal_def,hi.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton _) (measurableSet_singleton _),ENNReal.toReal_mul]
  rfl

theorem hit_conditional (hx : Measurable X) (hy : Measurable Y) (hi : IndepFun X (Y-X) μ)
    (y : G) :
    HasMean μ (fun ω ↦ hitProb μ (Y-X) (y-X ω)) (hitProb μ Y y) := by
  let W := Y-X
  have hw : Measurable W :=
    (Measurable.of_discrete (f := fun z : G × G ↦ z.1-z.2)).comp (hy.prodMk hx)
  let A := {z : G × G | z.1 + z.2 = y}
  have hm : MeasurableSet A := Set.to_countable A |>.measurableSet
  have hxy : μ.map (fun ω ↦ (X ω,W ω)) = (μ.map X).prod (μ.map W) :=
    hi.map_prod_eq_prod_map_map hx.aemeasurable hw.aemeasurable
  constructor
  · have hm' : Measurable (fun ω ↦ hitProb μ (Y-X) (y-X ω)) :=
      (Measurable.of_discrete (f := fun a ↦ hitProb μ (Y-X) (y-a))).comp hx
    refine Integrable.of_bound hm'.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hit_nonneg _ _ _)]
    exact hit_le_one _ _ _
  have he (x : G) : hitProb μ (Y-X) (y-x) =
      ∫ w, A.indicator (1 : G × G → ℝ) (x,w) ∂(μ.map W) := by
    rw [integral_map hw.aemeasurable .of_discrete]
    unfold hitProb
    rw [← integral_indicator_one (measurableSet_eq_fun hw (measurable_const (a := y-x)))]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [Set.indicator,A,Set.mem_ofPred,Pi.one_apply]
    rw [eq_sub_iff_add_eq']
  simp_rw [he]
  rw [← integral_map (f := fun x ↦ ∫ w, A.indicator (1 : G × G → ℝ) (x,w) ∂(μ.map W))
    hx.aemeasurable .of_discrete,
    ← integral_prod (A.indicator (1 : G × G → ℝ)) ((integrable_const 1).indicator hm),
    ← hxy,integral_indicator_one hm,map_measureReal_apply (hx.prodMk hw) hm]
  simp [hitProb,A,Set.preimage,W]

end
end
end PolynomialVisits
