module

public import PolynomialVisits.WeightedLevels
public import PolynomialVisits.ProjectedTilts
public import PolynomialVisits.TiltThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product of the original couplings as a countable weight -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

universe x
variable {Ω : I → Type x} {f : ∀ i, Ω i → ℝ} {w d : I → ℝ}
  {X : ∀ i, Ω i → J i → ℤ} {E : ∀ i, Ω i → Prop} {U : ∀ i, Ω i → ℝ}
  {r : ∀ i, PolynomialVisits.Row (J i)} {x₀ u₀ : ℝ}

theorem probability_product (hf : ∀ i, HasSum (f i) 1) (hw : ∀ i, Weight (f i)) :
    HasSum (massProduct f) 1 := by
  simpa only [prod_const_one] using! dependent_mass (fun i ↦ (hw i).pos) hf

theorem single_probability [DecidableEq I] (hf : ∀ i, HasSum (f i) 1) (hw : ∀ i, Weight (f i))
    (i : I) (Q : Ω i → Prop) :
    prob (massProduct f) (fun z ↦ Q (z i)) = prob (f i) Q := by
  let V := fun j (x : Ω j) ↦ ∀ h : j = i, Q (h ▸ x)
  have he : (fun z : ∀ j, Ω j ↦ Q (z i)) = fun z ↦ ∀ j, V j (z j) := by
    funext z
    exact propext ⟨fun h j e ↦ by subst j; exact h,fun h ↦ h i rfl⟩
  rw [he,prob_product hw,prod_eq_single i]
  · have hh : V i = Q := by funext x; simp [V]
    rw [hh]
  · intro j _ hj
    have hh : V j = fun _ ↦ True := by funext x; simp [V,hj]
    rw [hh]
    simpa [prob,part] using (hf j).tsum_eq
  · simp

theorem union_probability [DecidableEq I] (hf : ∀ i, HasSum (f i) 1) (hw : ∀ i, Weight (f i))
    (E : ∀ i, Ω i → Prop) :
    prob (massProduct f) (fun z ↦ ∃ i, E i (z i)) ≤ ∑ i, prob (f i) (E i) := by
  have hh := (weight_product hw).finite_union univ (fun i z ↦ E i (z i))
  simpa only [mem_univ,true_and,single_probability hf hw] using hh

abbrev Pair (J : I → Type*) (L M B : ℝ) (i : I) :=
  ℕ × ListSpace (J i) (observed L M B)

abbrev Plans (J : I → Type*) (L M B : ℝ) := ∀ i, Pair J L M B i

def Coupling.coupled : Plans J L M B → ℝ :=
  massProduct (fun i ↦ (G.plans i).plan.law)

theorem Coupling.coupled_weight : Weight G.coupled :=
  weight_product fun i ↦ (G.plans i).weight

theorem Coupling.coupled_mass : HasSum G.coupled 1 :=
  probability_product (fun i ↦ (G.plans i).law_sum) (fun i ↦ (G.plans i).weight)

theorem Coupling.coupled_measure (Q : Plans J L M B → Prop) :
    G.measure.real {z | Q (fun i ↦ (z i).1)} = prob G.coupled Q := by
  let ν := fun i ↦ (asPMF (G.plans i).weight (G.plans i).law_sum).toMeasure
  have hp (i) : MeasurePreserving Prod.fst (G.law i) (ν i) := by
    refine ⟨measurable_fst, Measure.ext_of_singleton (fun z ↦ ?_)⟩
    rw [Measure.map_apply measurable_fst (measurableSet_singleton _)]
    unfold ν
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hh := (G.counts i).measure_prob (fun w ↦ w.1 = z)
    rw [(G.counts i).first_event (fun b ↦ b = z)] at hh
    change _ = ENNReal.ofReal (total _ id z) at hh
    rw [total_id] at hh
    exact hh
  have he := measurePreserving_pi G.law ν (f := fun _ ↦ Prod.fst) hp
  exact (he.measureReal_preimage (s := {z | Q z})
    (Set.to_countable _).measurableSet.nullMeasurableSet).trans
    (pmf_pi _ _ Q)

end Blocks

end
end
end PolynomialVisits
