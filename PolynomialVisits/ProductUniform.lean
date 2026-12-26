module

public import PolynomialVisits.ProductShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform discrete samples and tests on a fixed number of independent observations -/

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

variable {r : ∀ i, J i → ℕ → ℝ≥0} {N : ∀ i, J i → ℕ → Ω i → ℕ}
  {U : ∀ i, Ω i → J i → ℤ} {Z : ∀ i, ℕ → Ω i → J i → ℤ}
  {L M h : ℕ} {S : Finset ℕ} {C D B : I → ℝ}
  {b : ∀ i, J i → ℝ} {F H δ : ℝ}

variable {D' : Type*}
  {e : I → Finset D'} {Y : ∀ i, Ω i → D'}

def sampleTuple (Y : ∀ i, Ω i → D') (z : ∀ i, Ω i) := fun i ↦ Y i (z i)

def Equiprobable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → D') (E : Finset D') : Prop :=
  (∀ᵐ z ∂μ, X z ∈ E) ∧ ∀ x ∈ E, μ.real {z | X z = x} = 1/E.card

variable [DecidableEq I]

omit [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)] [DecidableEq I] in
theorem real_rectangle (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : ∀ i, Set (Ω i)) :
    (Measure.pi μ).real {z | ∀ i, z i ∈ A i} = ∏ i, (μ i).real (A i) := by
  have he : {z | ∀ i, z i ∈ A i} = Set.univ.pi A := by ext; simp
  simp only [Measure.real_def,he,Measure.pi_pi,ENNReal.toReal_prod]

omit [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)] in
theorem tuple_equiprobable (he : ∀ i, Equiprobable (μ i) (Y i) (e i)) :
    Equiprobable (Measure.pi μ) (sampleTuple Y) (Fintype.piFinset e) := by
  constructor
  · have hh (i : I) := (measurePreserving_eval μ i).quasiMeasurePreserving.ae (he i).1
    filter_upwards [ae_all_iff.mpr hh] with z hz
    exact Fintype.mem_piFinset.mpr hz
  · intro x hx
    have hh : {z | sampleTuple Y z = x} = {z : ∀ i, Ω i | ∀ i, z i ∈ {y | Y i y = x i}} := by
      ext z; simp [sampleTuple,funext_iff]
    rw [hh,real_rectangle μ (fun i ↦ {z | Y i z = x i}),Fintype.card_piFinset,Nat.cast_prod]
    refine (prod_congr rfl fun i _ ↦ (he i).2 (x i) (Fintype.mem_piFinset.mp hx i)).trans ?_
    simp [one_div,Finset.prod_inv_distrib]

def sampleMean (E : Finset D') (f : D' → ℂ) := (∑ x ∈ E, f x) / E.card

theorem Equiprobable.mean {Ξ : Type*} [MeasurableSpace Ξ] [Countable Ξ]
    [MeasurableSingletonClass Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ξ → D'} {E : Finset D'} (he : Equiprobable ν X E) (f : D' → ℂ) :
    (∫ z, f (X z) ∂ν) = sampleMean E f := by
  let A (x : D') := {z | X z = x}
  have hm (x : D') : MeasurableSet (A x) := (Set.to_countable _).measurableSet
  have h : (fun z ↦ f (X z)) =ᵐ[ν]
      fun z ↦ ∑ x ∈ E, (A x).indicator (fun _ ↦ f x) z := by
    filter_upwards [he.1] with z hz
    simp [Set.indicator,A,hz]
  rw [integral_congr_ae h,integral_finsetSum _ (fun x _ ↦
    (integrable_const _).indicator (hm x)),sampleMean,Finset.sum_div]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [integral_indicator_const _ (hm x),show ν.real (A x) = 1/E.card from he.2 x hx]
  simp [Complex.real_smul,div_eq_mul_inv,mul_comm]

omit [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem Equiprobable.weighted {Ξ : Type*} [MeasurableSpace Ξ] [Countable Ξ]
    [MeasurableSingletonClass Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ξ → D'} {E : Finset D'} (he : Equiprobable ν X E) (f : D' → ℂ)
    {Y : Ξ → β} {Z : D' → β} (hy : ∀ z, Y z = Z (X z)) (k : β) :
    weightedLaw ν (f ∘ X) Y k =
      sampleMean E (fun a ↦ if Z a = k then f a else 0) := by
  rw [weightedLaw,←he.mean]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp only [Set.indicator,Function.comp_apply,Set.mem_ofPred_eq,hy]

theorem Equiprobable.test {Ξ : Type*} [MeasurableSpace Ξ] [Countable Ξ]
    [MeasurableSingletonClass Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ξ → D'} {E : Finset D'} (he : Equiprobable ν X E) (f : D' → ℂ)
    (hf : ∀ a ∈ E, ‖f a‖ ≤ 1) :
    UnitTest ν (f ∘ X) :=
  ⟨Measurable.of_discrete.aestronglyMeasurable,he.1.mono fun _ hz ↦ hf _ hz⟩

end
end
end PolynomialVisits
