module

public import PolynomialVisits.Polarization
public import PolynomialVisits.MeasureReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polarization of the tested masses with an arbitrary finite set of labels -/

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

variable {J : Type*} [DecidableEq J] {L : J → ℝ} {F : J → ι → ℝ → ℝ}
    (hF : ∀ j, Probe (F j) (L j))

omit [Fintype ι] in
theorem probe_zero (ι : Type*) : Probe (0 : ι → ℝ → ℝ) 0 :=
  probe_const (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl,le_rfl⟩) le_rfl

omit [Fintype ι] in
include hF in
theorem probe_sum (s : Finset J) : Probe (∑ i ∈ s, F i) (∑ i ∈ s, L i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact probe_zero _
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (hF j).add ih

include hF in
theorem eval_sum (s : Finset J) (μ : ι → FiniteMeasure I) :
    evalProbe (∑ i ∈ s, F i) μ = ∑ i ∈ s, evalProbe (F i) μ := by
  induction s using Finset.induction_on with
  | empty => simp [evalProbe]
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj,eval_add (hF j) (probe_sum hF s),ih]

variable [Fintype J]

include hF in
theorem masked_total (s : Finset J) (μ : ι → FiniteMeasure I) :
    (∑ i, mask s (fun j ↦ evalProbe (F j) μ) i) = evalProbe (∑ i ∈ sᶜ, F i) μ := by
  rw [eval_sum hF,← filter_mem_eq_inter (s := univ) (t := sᶜ) |>.trans (univ_inter _)]
  simp [sum_filter,mask,ite_not]

include hF in
theorem eval_product (μ : ι → FiniteMeasure I) :
    (∏ i, evalProbe (F i) μ) = (↑(Fintype.card J).factorial : ℝ)⁻¹ *
      ∑ s ∈ (univ : Finset J).powerset, (-1:ℝ)^s.card *
        evalProbe (∑ i ∈ sᶜ, F i) μ ^ Fintype.card J := by
  rw [product_by_powers]
  simp_rw [masked_total hF]

def productFormula (Q : ProbabilityMeasure (ι → FiniteMeasure I)) (F : J → ι → ℝ → ℝ) :=
  (↑(Fintype.card J).factorial : ℝ)⁻¹ *
    ∑ s ∈ (univ : Finset J).powerset, (-1:ℝ)^s.card *
      ∫ μ, evalProbe (∑ i ∈ sᶜ, F i) μ ^ Fintype.card J ∂(Q : Measure (ι → FiniteMeasure I))

include hF in
theorem product_mean (hi : ∀ s : Finset J, Integrable
    (fun μ ↦ evalProbe (∑ i ∈ s, F i) μ ^ Fintype.card J) Q) :
    Integrable (fun μ ↦ ∏ i, evalProbe (F i) μ) Q ∧
    (∫ μ, ∏ i, evalProbe (F i) μ ∂(Q : Measure (ι → FiniteMeasure I))) = productFormula Q F := by
  have he (s : Finset J) := (hi sᶜ).const_mul ((-1:ℝ)^s.card)
  simp_rw [eval_product hF]
  refine ⟨(integrable_finsetSum _ (fun s _ ↦ he s)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun s _ ↦ he s)]
  simp only [productFormula,integral_const_mul]

end Occupation

end
end
end PolynomialVisits
