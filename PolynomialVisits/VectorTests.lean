module

public import PolynomialVisits.JointMethod
public import PolynomialVisits.GammaProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Laplace convergence on the nonnegative orthant -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {ι : Type*} [Fintype ι] {x v c : ι → ℝ} {a : ι}
    {α : Type*} {l : Filter α} {P : α → ProbabilityMeasure (ι → ℝ)} {Q : ProbabilityMeasure (ι → ℝ)}

def vectorTests (ι : Type*) [Fintype ι] : Set ((ι → ℝ) → ℝ) :=
  {h | Continuous h ∧ (∀ x, 0 ≤ h x) ∧ ∃ v, (∀ a, 0 ≤ v a) ∧ Set.EqOn h (paired v) (cone ι)}

def sizeOfVec (x : ι → ℝ) := ∑ a, |x a|

theorem positive_part (a : ι) : (fun x ↦ max (x a) 0) ∈ vectorTests ι := by
  refine ⟨(continuous_apply a).max continuous_const,fun _ ↦ le_max_right ..,
    (fun b ↦ if b = a then 1 else 0),fun b ↦ by dsimp; split <;> simp,?_⟩
  intro x hx
  simp [paired,ite_mul,max_eq_left (hx a)]

theorem negative_part (a : ι) : (fun x ↦ max (-x a) 0) ∈ vectorTests ι := by
  refine ⟨(continuous_apply a).neg.max continuous_const,fun _ ↦ le_max_right ..,
    0,fun _ ↦ le_rfl,?_⟩
  intro x hx
  simp [paired,max_eq_right (neg_nonpos.mpr (hx a))]

theorem size_linear (hx : x ∈ cone ι) : sizeOfVec x = paired 1 x := by
  simp [sizeOfVec,paired,fun a ↦ abs_of_nonneg (hx a)]

theorem size_continuous (ι : Type*) [Fintype ι] : Continuous (sizeOfVec (ι := ι)) :=
  continuous_finsetSum _ fun a _ ↦ (continuous_apply a).abs

theorem vector_determines (ι : Type*) [Fintype ι] :
    Determines (vectorTests ι) sizeOfVec := by
  refine ⟨fun _ h ↦ h.1,fun _ h ↦ h.2.1,?_,?_,
    ⟨size_continuous ι,fun x ↦ sum_nonneg fun _ _ ↦ abs_nonneg _,1,
      fun _ ↦ zero_le_one,fun _ hx ↦ size_linear hx⟩,?_⟩
  · rintro h ⟨hc,hn,v,hv,he⟩ k ⟨kc,kn,w,hw,ke⟩
    refine ⟨hc.add kc,fun x ↦ add_nonneg (hn x) (kn x),v+w,
      fun a ↦ add_nonneg (hv a) (hw a),?_⟩
    intro x hx
    simp [he hx,ke hx,paired,add_mul,sum_add_distrib]
  · intro x y he
    obtain ⟨a,ha⟩ := Function.ne_iff.mp he
    by_cases h : max (x a) 0 = max (y a) 0
    · refine ⟨_,negative_part a,?_⟩
      intro hh
      apply ha
      rw [← max_zero_sub_max_neg_zero_eq_self (x a),h,hh,max_zero_sub_max_neg_zero_eq_self]
    · exact ⟨_,positive_part a,h⟩
  · intro a ha
    refine (isCompact_closedBall (0 : ι → ℝ) a).of_isClosed_subset
      (isClosed_le (size_continuous ι) continuous_const) ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg ha).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact (single_le_sum (f := fun b ↦ |x b|) (fun b _ ↦ abs_nonneg _) (mem_univ i)).trans hx

theorem functional_paired (hq : ∀ᵐ x ∂(Q : Measure (ι → ℝ)), x ∈ cone ι)
    {h : (ι → ℝ) → ℝ} (he : Set.EqOn h (paired v) (cone ι)) :
    functional Q h = ∫ x, exp (-paired v x) ∂Q :=
  integral_congr_ae (hq.mono fun _ hx ↦ by dsimp; rw [he hx])

theorem vector_limit {M : ℝ} (hm : ∀ᶠ u in l, MeanBound sizeOfVec M (P u))
    (hp : ∀ᶠ u in l, ∀ᵐ x ∂(P u : Measure (ι → ℝ)), x ∈ cone ι)
    (hq : ∀ᵐ x ∂(Q : Measure (ι → ℝ)), x ∈ cone ι)
    (he : ∀ v, (∀ a, 0 ≤ v a) →
      Tendsto (fun u ↦ ∫ x, exp (-paired v x) ∂(P u : Measure (ι → ℝ))) l (𝓝 (∫ x, exp (-paired v x) ∂(Q : Measure (ι → ℝ))))) :
    Tendsto P l (𝓝 Q) := by
  refine (vector_determines ι).weak_limit hm ?_
  rintro h ⟨_,_,v,hv,he'⟩
  rw [functional_paired hq he']
  exact (he v hv).congr' (hp.mono fun _ hu ↦ (functional_paired hu he').symm)

end Occupation

end
end
end PolynomialVisits
