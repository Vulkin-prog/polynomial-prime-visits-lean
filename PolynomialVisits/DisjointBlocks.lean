module

public import PolynomialVisits.Increments

/-! # Joint independence of any family of disjoint finite blocks -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω ι κ β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
  [Countable β] [MeasurableSingletonClass β] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ι → Ω → β}

theorem independent_blocks (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (S : κ → Finset ι) (hd : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    iIndepFun (fun (i : κ) (z : Ω) (a : S i) ↦ X a.val z) μ := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro T A hA
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hiT ih =>
    let U := T.biUnion S
    have hu : Disjoint (S i) U :=
      (disjoint_biUnion_right ..).mpr fun j hj ↦ hd (fun h ↦ hiT (h ▸ hj))
    let pull (j : κ) (hj : j ∈ T) (y : U → β) (a : S j) :=
      y ⟨a.val,subset_biUnion_of_mem S hj a.2⟩
    let B : Set (U → β) := {y | ∀ j, ∀ hj : j ∈ T, pull j hj y ∈ A j}
    let Y (j : κ) (z : Ω) (a : S j) := X a.val z
    have he : (fun z (a : U) ↦ X a.val z) ⁻¹' B = ⋂ j ∈ T, Y j ⁻¹' A j := by
      ext z
      simp only [Set.mem_preimage,B,Set.mem_ofPred_eq,Set.mem_iInter]
      rfl
    have ha := (hi.indepFun_finset _ _ hu hm).measure_inter_preimage_eq_mul (A i) B
      (hA _ (mem_insert_self ..)) (Set.to_countable _).measurableSet
    rw [he] at ha
    have hg : (⋂ j ∈ insert i T, Y j ⁻¹' A j) = Y i ⁻¹' A i ∩ ⋂ j ∈ T, Y j ⁻¹' A j := by
      ext z
      simp
    change μ (⋂ j ∈ insert i T, Y j ⁻¹' A j) = _
    rw [hg,prod_insert hiT,←ih (fun j hj ↦ hA j (mem_insert_of_mem hj))]
    exact ha

end
end
end PolynomialVisits
