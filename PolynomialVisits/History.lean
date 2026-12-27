module

public import PolynomialVisits.FourierRanges
public import PolynomialVisits.StepLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independence of the prime lists before and after a time -/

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

abbrev Records (J : I → Type*) (T : Finset ℕ) := ∀ i, ListSpace (J i) T

variable {T U : Finset ℕ}

def history (hT : T ⊆ observed L M B) (z : Plans J L M B) : Records J T :=
  fun i ↦ project hT (z i).2

def Coupling.pathLaw : Measure (Plans J L M B) :=
  (asPMF G.coupled_weight G.coupled_mass).toMeasure

instance : IsProbabilityMeasure G.pathLaw := by unfold Coupling.pathLaw; infer_instance

theorem Coupling.path_mass (Q : Plans J L M B → Prop) :
    G.pathLaw.real {z | Q z} = prob G.coupled Q :=
  asPMF_real G.coupled_weight G.coupled_mass Q

include D in
theorem Prepared.history_law (hT : T ⊆ observed L M B) (a : Records J T) :
    G.pathLaw.real {z | history hT z = a} = ∏ i, distribution (P i) (s i) T (a i) := by
  rw [G.path_mass]
  have he : (fun z : Plans J L M B ↦ history hT z = a) =
      fun z ↦ ∀ i, project hT (z i).2 = a i := by
    funext z; simp [history,funext_iff]
  rw [he,Coupling.coupled,prob_product (fun i ↦ (G.plans i).weight)
    (fun i z ↦ project hT z.2 = a i)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [(G.plans i).second (fun x ↦ project hT x = a i),←total_as_prob]
  exact (D.data i).sample.scale.roots.project_list (G.plans i).prime hT (s i) (a i)

theorem Coupling.path_pair (a : Records J T) (b : Records J (observed L M B \ T))
    (hT : T ⊆ observed L M B) :
    G.pathLaw.real {z | history hT z = a ∧ history sdiff_subset z = b} =
      (∏ i, distribution (P i) (s i) T (a i)) *
        ∏ i, distribution (P i) (s i) (observed L M B \ T) (b i) := by
  let e (i : I) := splitList (α := J i → ℕ) hT
  let f (i : I) (z : Pair J L M B i) := z.2 = (e i).symm (a i,b i)
  have he : (fun z : Plans J L M B ↦ history hT z = a ∧ history sdiff_subset z = b) =
      fun z ↦ ∀ i, f i (z i) := by
    funext z
    simp only [f,Equiv.eq_symm_apply,e,splitList,Equiv.coe_fn_mk,
      Prod.mk.injEq,forall_and,history,funext_iff]
  rw [G.path_mass,he,Coupling.coupled,prob_product (fun i ↦ (G.plans i).weight) f,
    ←prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  change total (G.plans i).plan.law Prod.snd ((e i).symm (a i,b i)) = _
  rw [(G.plans i).model_marginal,distribution_split hT]
  change distribution _ _ _ (e i ((e i).symm (a i,b i))).1 *
    distribution _ _ _ (e i ((e i).symm (a i,b i))).2 = _
  rw [Equiv.apply_symm_apply]

include D in
theorem Prepared.history_indep (hT : T ⊆ observed L M B) :
    IndepFun (history (J := J) hT)
      (history (sdiff_subset : observed L M B \ T ⊆ observed L M B)) G.pathLaw := by
  let hU : observed L M B \ T ⊆ observed L M B := sdiff_subset
  have ha : Measurable (history (J := J) hT) := .of_discrete
  have hb : Measurable (history (J := J) hU) := .of_discrete
  rw [indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable]
  refine Measure.ext_of_singleton ?_
  rintro ⟨x,y⟩
  have he : {(x,y)} = ({x} : Set (Records J T)) ×ˢ {y} := by simp
  rw [Measure.map_apply (ha.prodMk hb) (measurableSet_singleton _),he,
    Measure.prod_prod,Measure.map_apply ha (measurableSet_singleton _),
    Measure.map_apply hb (measurableSet_singleton _)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  change G.pathLaw.real {z | history hT z = x ∧ history hU z = y} =
    G.pathLaw.real {z | history hT z = x} * G.pathLaw.real {z | history hU z = y}
  rw [D.history_law G hT, D.history_law G hU]
  exact G.path_pair x y hT

end Blocks

end
end
end PolynomialVisits
