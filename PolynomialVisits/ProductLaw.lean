module

public import PolynomialVisits.BlockVariation

/-! # Laws at one time and independence of vectors of increments -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

universe u v w z

variable {I : Type z} [Fintype I] {Ω : I → Type w}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

variable {J : I → Type u} [∀ i, Fintype (J i)]
  {β : Type v} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {κ : Type*} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
open ProbabilityTheory



def mergeTime (X : ∀ i, Ω i → J i → β) (z : ∀ i, Ω i) :=
  joinBlocks fun i ↦ X i (z i)

omit [Countable β] in
theorem map_time (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : ∀ i, Ω i → J i → β) (x : (Σ i, J i) → β) :
    (Measure.pi μ).map (mergeTime X) {x} =
      ∏ i, (μ i).map (X i) {fun b ↦ x ⟨i,b⟩} := by
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have he : mergeTime X ⁻¹' {x} = Set.univ.pi (fun i ↦ X i ⁻¹' {fun b ↦ x ⟨i,b⟩}) := by
    ext z
    simp [mergeTime,joinBlocks,funext_iff,Sigma.forall,Set.mem_pi]
  rw [he,Measure.pi_pi]
  exact prod_congr rfl fun i _ ↦
    (Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)).symm

theorem merge_law {X : ∀ i, Ω i → J i → β} {ν : ∀ i, J i → Measure β}
    [∀ i j, IsProbabilityMeasure (ν i j)] (h : ∀ i, HasLaw (X i) (Measure.pi (ν i)) (μ i)) :
    HasLaw (mergeTime X) (Measure.pi (fun p : Σ i, J i ↦ ν p.1 p.2)) (Measure.pi μ) := by
  refine ⟨Measurable.of_discrete.aemeasurable,Measure.ext_of_singleton fun x ↦ ?_⟩
  rw [map_time,Measure.pi_singleton,Fintype.prod_sigma]
  exact prod_congr rfl fun i _ ↦ by rw [(h i).map_eq,Measure.pi_singleton]

theorem merge_increments {T : Type*} [Fintype T] {X : ∀ i, T → Ω i → J i → β}
    (h : ∀ i, iIndepFun (X i) (μ i)) :
    iIndepFun (fun k ↦ mergeTime fun i ↦ X i k) (Measure.pi μ) := by
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun k ↦ Measurable.of_discrete.aemeasurable)).mpr ?_
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),Measure.pi_singleton]
  let F (i : I) (z : Ω i) := fun k ↦ X i k z
  let y (i : I) := fun k b ↦ x k ⟨i,b⟩
  have he : (fun (z : ∀ i, Ω i) k ↦ mergeTime (fun i ↦ X i k) z) ⁻¹' {x} =
      Set.univ.pi (fun i ↦ F i ⁻¹' {y i}) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,forall_const]
    constructor
    · exact fun hz i ↦ funext fun k ↦ funext fun b ↦ congrFun (congrFun hz k) ⟨i,b⟩
    exact fun hz ↦ funext fun k ↦ funext fun p ↦ congrFun (congrFun (hz p.1) k) p.2
  rw [he,Measure.pi_pi]
  simp_rw [map_time]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [←Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hi : (μ i).map (F i) = Measure.pi (fun k ↦ (μ i).map (X i k)) :=
    (h i).map_fun_eq_pi_map (fun _ ↦ Measurable.of_discrete.aemeasurable)
  rw [hi,Measure.pi_singleton]

end
end
end PolynomialVisits
