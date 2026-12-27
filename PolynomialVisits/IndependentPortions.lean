module

public import PolynomialVisits.TimeRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independence of restrictions in time and across distinct groups -/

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

open ProbabilityTheory
variable [DecidableEq ι] {J : Type*} [Fintype J] {S : J → ι → Set ℝ}
    (hd : NonnegForm D) (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hv : HasTransform Q c D)

omit [DecidableEq ι] in
theorem zero_sample : (0 : (ι → FiniteMeasure I) → ℝ) ∈ sampleTests ι := by
  refine ⟨0,fun _ _ ↦ le_rfl,?_⟩
  ext μ
  simp [sampleTest]

include hd hc hv in
theorem independent_portions (hs : ∀ j a, TimeSet (S j a))
    (hsep : ∀ i j, i ≠ j → ∀ a b, ∀ t ∈ S i a, t ∈ S j b → D a b = 0) :
    iIndepFun (fun j ↦ portion (S j)) (Q : Measure (ι → FiniteMeasure I)) := by
  let : BorelSpace (ι → FiniteMeasure I) := inferInstance
  let : BorelSpace (J → ι → FiniteMeasure I) := Pi.borelSpace
  refine (sample_determines ι).independent zero_sample (fun i ↦ portion_measurable (hs i)) ?_
  intro f hf
  have he (i : J) : ∃ g : ι → C(I,ℝ), (∀ a t, 0 ≤ g a t) ∧ f i = sampleTest g := hf i
  choose g hg hg' using he
  let F := fun j ↦ restrictTest (S j) (extendTest (g j))
  have hF (i : J) : Probe (F i) (∑ a, ‖g i a‖) :=
    restricted_probe (extend_probe (hg i)) (hs i)
  have he' (i : J) (μ : ι → FiniteMeasure I) : f i (portion (S i) μ) = evalProbe (F i) μ := by
    rw [hg',portion_test (hs i)]
  simp_rw [he']
  refine HasTransform.product hF hd hc hv ?_
  intro i j hij u _ a b ha hb
  refine hsep i j hij a b u ?_ ?_
  · by_contra hn
    exact ha (Set.indicator_of_notMem hn _)
  · by_contra hn
    exact hb (Set.indicator_of_notMem hn _)

include hd hc hv in
theorem independent_windows (s t : J → ℝ) (hp : Pairwise fun i j ↦
    Disjoint (Set.Ioc (s i) (t i)) (Set.Ioc (s j) (t j))) :
    iIndepFun (fun j ↦ portion (fun _ ↦ Set.Ioc (s j) (t j))) (Q : Measure (ι → FiniteMeasure I)) :=
  independent_portions hd hc hv (fun _ _ ↦ interval_time ..)
    (fun _ _ hij _ _ _ hu hu' ↦ (Set.disjoint_left.mp (hp hij) hu hu').elim)

def groupView (r : ι → J) (j : J) (μ : ι → FiniteMeasure I) (a : {a // r a = j}) := μ a

include hd hc hv in
theorem independent_groups (r : ι → J) (hs : ∀ a b, r a ≠ r b → D a b = 0) :
    iIndepFun (groupView r) (Q : Measure (ι → FiniteMeasure I)) := by
  let S := fun j a ↦ if r a = j then (Set.univ : Set ℝ) else ∅
  have ht (i a) : TimeSet (S i a) := by
    unfold S
    split
    · exact whole_time
    · exact no_time
  have he : iIndepFun (fun j ↦ portion (S j)) (Q : Measure (ι → FiniteMeasure I)) := by
    refine independent_portions hd hc hv ht ?_
    intro i j hij a b t hi hj
    have ha : r a = i := by by_contra hn; simp [S,hn] at hi
    have hb : r b = j := by by_contra hn; simp [S,hn] at hj
    exact hs a b (by rwa [ha,hb])
  have h := he.comp (groupView r) (fun _ ↦ Measurable.of_eval fun a ↦ measurable_pi_apply _)
  have h' : (fun i ↦ groupView r i ∘ portion (S i)) = groupView r := by
    funext j μ a
    simp [groupView,portion,S,a.2]
  rwa [h'] at h

end Occupation

end
end
end PolynomialVisits
