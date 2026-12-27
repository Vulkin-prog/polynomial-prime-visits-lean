module

public import PolynomialVisits.ProbeProducts
public import PolynomialVisits.LimitFunctional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Factorizing the response when cross terms vanish pointwise -/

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
variable [DecidableEq ι] [Fintype J] (hd : NonnegForm D)
    (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) {r : ι → ℝ → ℝ}
    {B : ℝ} (hr : Probe r B)

def decouple (D : ι → ι → ℝ) (h r : ι → ℝ → ℝ) :=
  ∀ u ∈ Set.Ioo (0:ℝ) 1, ∀ a b, h a u ≠ 0 → r b u ≠ 0 → D a b = 0

def partialResponse (D : ι → ι → ℝ) (h r : ι → ℝ → ℝ) (a : ι) (u : ℝ) :=
  1 + (-1) * advance D h (response D (h+r) (-1)) a u

include hd hh hr in
theorem partial_active (he : decouple D h r) (hu : u ∈ Set.Ioo (0:ℝ) 1) (a : ι)
    (ha : h a u ≠ 0) : partialResponse D h r a u = response D (h+r) (-1) a u := by
  have he' : Resolves D (h+r) (-1) (response D (h+r) (-1)) :=
    response_resolves (hh.add hr) hd neg_one_lt_zero.le
  rw [partialResponse,he' a u hu,advance,advance]
  congr 2
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases hb : r b u = 0
  · simp [follow,hb]
  · simp [follow,he u hu a b ha hb]

include hd hh hr in
theorem partial_resolves (he : decouple D h r) : Resolves D h (-1) (partialResponse D h r) := by
  intro a u hu
  rw [partialResponse,advance,advance]
  congr 2
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases hb : h b u = 0
  · simp [follow,hb]
  · rw [follow,follow,partial_active hh hd hr he hu b hb]

include hd hh hr in
theorem active_response (he : decouple D h r) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (a : ι) (ha : h a u ≠ 0) :
    response D (h+r) (-1) a u = response D h (-1) a u :=
  (partial_active hh hd hr he hu a ha).symm.trans
    (response_unique hh hd neg_one_lt_zero.le (partial_resolves hh hd hr he) a hu)

include hd hh hr in
theorem split_opening (c : ι → ℝ) (he : decouple D h r) (he' : decouple D r h)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    opening c (h+r) (response D (h+r) (-1)) u =
      opening c h (response D h (-1)) u + opening c r (response D r (-1)) u := by
  rw [opening,opening,opening,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [bonus,Pi.add_apply,mul_add,add_mul]
  congr 1
  · by_cases ha : h a u = 0
    · simp [ha]
    · rw [active_response hh hd hr he hu a ha]
  · by_cases ha : r a u = 0
    · simp [ha]
    · rw [add_comm h r,active_response hr hd hh he' hu a ha]

include hd hh hr hc in
theorem split_transform (he : decouple D h r) (he' : decouple D r h) :
    transform c D (h+r) = transform c D h * transform c D r := by
  rw [transform,transform,transform,← exp_add,← neg_add,← integral_add
    (response_integrable hc hh hd) (response_integrable hc hr hd)]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact split_opening hh hd hr c he he' hu

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
theorem probe_witness {s : Finset J} {a : ι} (h : (∑ i ∈ s, F i) a u ≠ 0) :
    ∃ i ∈ s, F i a u ≠ 0 := by
  by_contra! h'
  simp only [Finset.sum_apply] at h
  exact h (sum_eq_zero h')

omit [Fintype J] in
include hc hd hF in
theorem family_transform (he : Pairwise fun i j ↦ decouple D (F i) (F j)) (s : Finset J) :
    transform c D (∑ i ∈ s, F i) = ∏ i ∈ s, transform c D (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [transform,opening,bonus]
  | @insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,← ih]
    refine split_transform (hF j) hd hc (probe_sum hF s) ?_ ?_
    · intro u hu a b ha hb
      obtain ⟨i,hi,hi'⟩ := probe_witness hb
      exact he (ne_of_mem_of_not_mem hi hj).symm u hu a b ha hi'
    · intro u hu a b ha hb
      obtain ⟨i,hi,hi'⟩ := probe_witness ha
      exact he (ne_of_mem_of_not_mem hi hj) u hu a b hi' hb

def HasTransform (Q : ProbabilityMeasure (ι → FiniteMeasure I)) (c : ι → ℝ) (D : ι → ι → ℝ) :=
  ∀ {h H}, Probe h H → functional Q (evalProbe h) = transform c D h

include hc hd hF in
theorem HasTransform.product (hv : HasTransform Q c D)
    (he : Pairwise fun i j ↦ decouple D (F i) (F j)) :
    (∫ x, exp (-(∑ i, evalProbe (F i) x)) ∂(Q : Measure (ι → FiniteMeasure I))) =
      ∏ i, ∫ x, exp (-evalProbe (F i) x) ∂(Q : Measure (ι → FiniteMeasure I)) := by
  simp_rw [← eval_sum hF]
  rw [show (∫ x, exp (-evalProbe (∑ i, F i) x) ∂(Q : Measure (ι → FiniteMeasure I))) =
    transform c D (∑ i, F i) from hv (probe_sum hF _),family_transform hF hd hc he]
  exact prod_congr rfl fun i _ ↦ (hv (hF i)).symm

end Occupation

end
end
end PolynomialVisits
