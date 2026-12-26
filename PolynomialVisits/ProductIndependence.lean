module

public import PolynomialVisits.BlockProjection
public import PolynomialVisits.Counts

/-! # Joining independent finite families with arbitrary countable coordinates -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

universe u v w z

variable {I : Type z} [Fintype I] [DecidableEq I] {Ω : I → Type w}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

variable {J : I → Type u} [∀ i, Fintype (J i)]
  {β : Type v} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {κ : Type*} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
open ProbabilityTheory

omit [DecidableEq I] [Countable β] [MeasurableSingletonClass β] in
theorem map_block (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : I) (f : Ω i → β) :
    (Measure.pi μ).map (fun z ↦ f (z i)) = (μ i).map f := by
  rw [←(measurePreserving_eval μ i).map_eq,Measure.map_map Measurable.of_discrete
    (measurable_pi_apply i)]
  rfl

omit [DecidableEq I] in
theorem blocks_independent {f : ∀ i, J i → Ω i → β}
    (h : ∀ i, iIndepFun (f i) (μ i)) :
    iIndepFun (fun p : Σ i, J i ↦ fun z : ∀ i, Ω i ↦ f p.1 p.2 (z p.1)) (Measure.pi μ) := by
  let F (i : I) (z : Ω i) := fun j ↦ f i j z
  have hw (i : I) : MeasurePreserving (F i) (μ i) (Measure.pi (fun j ↦ (μ i).map (f i j))) :=
    ⟨Measurable.of_discrete,(h i).map_fun_eq_pi_map
      (fun j ↦ Measurable.of_discrete.aemeasurable)⟩
  let ν := fun i ↦ Measure.pi (fun j ↦ (μ i).map (f i j))
  have hi := measurePreserving_pi μ ν hw
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun p ↦ Measurable.of_discrete.aemeasurable)).mpr ?_
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have he : (fun (z : ∀ i, Ω i) (p : Σ i, J i) ↦ f p.1 p.2 (z p.1)) ⁻¹' {x} =
      (fun (z : ∀ i, Ω i) i ↦ F i (z i)) ⁻¹' {fun i j ↦ x ⟨i,j⟩} := by
    ext z
    simp [funext_iff,F,Sigma.forall]
  rw [he,hi.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    Measure.pi_singleton, Measure.pi_singleton,Fintype.prod_sigma]
  simp only [ν,Measure.pi_singleton,map_block]

omit [DecidableEq I] in
theorem block_pair {i : I} {f g : Ω i → ℕ} (h : IndepFun f g (μ i)) :
    IndepFun (fun z ↦ f (z i)) (fun z ↦ g (z i)) (Measure.pi μ) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mpr ?_
  rw [map_block μ i (fun x ↦ (f x,g x)),map_block μ i f,map_block μ i g]
  exact h.map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable

end
end
end PolynomialVisits
