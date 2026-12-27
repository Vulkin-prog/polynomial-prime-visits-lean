module

public import PolynomialVisits.JointMethod
public import PolynomialVisits.GammaProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A product criterion for independence of random elements -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {X J : Type*} [TopologicalSpace X] {A : Set (X → ℝ)} {g : X → ℝ}
    (ha : Determines A g) (hz : 0 ∈ A)
variable [Fintype J]

def jointTest (h : J → X → ℝ) (x : J → X) := ∑ i, h i (x i)
def jointTests (J : Type*) [Fintype J] (A : Set (X → ℝ)) :=
  {f : (J → X) → ℝ | ∃ h : J → X → ℝ, (∀ i, h i ∈ A) ∧ f = jointTest h}

include ha in
theorem Determines.joint_continuous {h : J → X → ℝ} (hh : ∀ i, h i ∈ A) :
    Continuous (jointTest h) :=
  continuous_finsetSum _ fun i _ ↦ (ha.continuous _ (hh i)).comp (continuous_apply i)

include ha hz in
theorem Determines.product (J : Type*) [Fintype J] :
    Determines (jointTests J A) (jointTest (fun _ ↦ g)) := by
  refine ⟨?_,?_,?_,?_,⟨_,fun _ ↦ ha.cost,rfl⟩,?_⟩
  · rintro _ ⟨h,hh,rfl⟩
    exact ha.joint_continuous hh
  · rintro _ ⟨h,hh,rfl⟩ x
    exact sum_nonneg fun i _ ↦ ha.nonneg _ (hh i) (x i)
  · rintro _ ⟨h,hh,rfl⟩ _ ⟨k,hk,rfl⟩
    exact ⟨fun i x ↦ h i x + k i x,fun i ↦ ha.add _ (hh i) _ (hk i),
      funext fun _ ↦ (sum_add_distrib ..).symm⟩
  · intro x y he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    obtain ⟨h,hh,hn⟩ := ha.separates _ _ hi
    let k := fun j ↦ if j = i then h else 0
    have hk (j : J) : k j ∈ A := by unfold k; split <;> assumption
    have he' (v : J → X) : jointTest k v = h (v i) := by
      rw [jointTest,sum_eq_single i]
      · simp [k]
      · exact fun b _ hb ↦ by simp [k,hb]
      · simp
    exact ⟨_,⟨_,hk,rfl⟩,by rwa [he',he']⟩
  · intro t ht
    refine (isCompact_univ_pi (fun _ : J ↦ ha.sublevel t ht)).of_isClosed_subset
      (isClosed_le (ha.joint_continuous (fun _ ↦ ha.cost)) continuous_const) ?_
    intro x hx i _
    exact (single_le_sum (f := fun b ↦ g (x b))
      (fun b _ ↦ ha.nonneg _ ha.cost _) (mem_univ i)).trans hx

variable [MeasurableSpace X] [BorelSpace X] [BorelSpace (J → X)] [HasOuterApproxClosed (J → X)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : J → Ω → X}

include ha hz in
theorem Determines.independent (hm : ∀ i, Measurable (Y i))
    (hf : ∀ h : J → X → ℝ, (∀ i, h i ∈ A) →
      (∫ x, exp (-(∑ i, h i (Y i x))) ∂P) = ∏ i, ∫ x, exp (-h i (Y i x)) ∂P) :
    iIndepFun Y P := by
  have he : Measurable (fun x i ↦ Y i x) := Measurable.of_eval hm
  let Q : ProbabilityMeasure (J → X) := ⟨P.map (fun x i ↦ Y i x),
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance⟩
  let ν := fun i ↦ P.map (Y i)
  have hv : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  let R : ProbabilityMeasure (J → X) := ⟨Measure.pi ν,by infer_instance⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)]
  change (Q : Measure (J → X)) = (R : Measure (J → X))
  apply congrArg (fun q : ProbabilityMeasure (J → X) ↦ (q : Measure (J → X)))
  refine (ha.product hz J).ext ?_
  rintro _ ⟨h,hh,rfl⟩
  change (∫ x, exp (-jointTest h x) ∂(P.map (fun x i ↦ Y i x))) =
    ∫ x, exp (-jointTest h x) ∂Measure.pi ν
  rw [integral_map (f := fun x ↦ exp (-jointTest h x)) he.aemeasurable (ha.joint_continuous hh).neg.rexp.aestronglyMeasurable]
  have hw (x : J → X) : exp (-jointTest h x) = ∏ i, exp (-h i (x i)) := by
    rw [jointTest,← sum_neg_distrib,exp_sum]
  conv_rhs => simp only [hw]
  rw [integral_fintype_prod_eq_prod (μ := ν) (fun i x ↦ exp (-h i x))]
  refine (hf h hh).trans (prod_congr rfl fun i _ ↦ ?_)
  exact (integral_map (f := fun x ↦ exp (-h i x)) (hm i).aemeasurable
    (ha.continuous _ (hh i)).neg.rexp.aestronglyMeasurable).symm

end Occupation

end
end
end PolynomialVisits
