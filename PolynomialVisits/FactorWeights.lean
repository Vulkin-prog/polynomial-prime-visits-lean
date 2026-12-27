module

public import PolynomialVisits.BlockMass
public import PolynomialVisits.BlockPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nonnegative countable weights for the scheme of quotient projections -/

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
variable {Ω : I → Type x} {α₀ : Type*}
  {f : ∀ i, Ω i → ℝ} {μ : α₀ → ℝ} {b : I → ℝ}

def massProduct (f : ∀ i, Ω i → ℝ) (z : ∀ i, Ω i) :=
  ∏ i, f i (z i)

theorem weight_product (hf : ∀ i, Weight (f i)) : Weight (massProduct f) :=
  Weight.of_sum (fun _ ↦ prod_nonneg fun i _ ↦ (hf i).pos _)
    (dependent_mass (fun i ↦ (hf i).pos) (fun i ↦ (hf i).sum.hasSum))

theorem prob_scale (μ : α₀ → ℝ) (D : ℝ) (Q : α₀ → Prop) :
    prob (fun x ↦ μ x / D) Q = prob μ Q / D := by
  rw [prob,prob,←tsum_div_const]
  exact tsum_congr fun x ↦ by unfold part; split <;> simp

theorem prob_product (hf : ∀ i, Weight (f i)) (E : ∀ i, Ω i → Prop) :
    prob (massProduct f) (fun z ↦ ∀ i, E i (z i)) = ∏ i, prob (f i) (E i) := by
  have hh := dependent_mass (fun i ↦ ((hf i).part (E i)).pos) (fun i ↦ (hf i).event (E i))
  refine (tsum_congr ?_).trans hh.tsum_eq
  intro z
  by_cases h : ∀ i, E i (z i)
  · simp [part,massProduct,h]
  rw [part,ite_eq_right h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (show part (f i) (E i) (z i) = 0 by simp [part,hi])).symm

def asPMF (hμ : Weight μ) (h : HasSum μ 1) : PMF α₀ :=
  ⟨fun z ↦ ENNReal.ofReal (μ z), by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [←ENNReal.ofReal_tsum_of_nonneg hμ.pos hμ.sum,h.tsum_eq,ENNReal.ofReal_one]⟩

theorem asPMF_real [MeasurableSpace α₀] [MeasurableSingletonClass α₀] [Countable α₀]
    (hμ : Weight μ) (h : HasSum μ 1) (Q : α₀ → Prop) :
    (asPMF hμ h).toMeasure.real {z | Q z} = prob μ Q := by
  have he : (asPMF hμ h).toMeasure {z | Q z} = ENNReal.ofReal (prob μ Q) := by
    rw [PMF.toMeasure_apply _ (Set.to_countable _).measurableSet,
      prob,ENNReal.ofReal_tsum_of_nonneg (hμ.part Q).pos (hμ.part Q).sum]
    refine tsum_congr fun z ↦ ?_
    by_cases hh : Q z <;> simp [Set.indicator,hh,Matching.part,asPMF]
    rfl
  rw [Measure.real_def,he,ENNReal.toReal_ofReal (hμ.prob_nonneg Q)]

variable [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)]
  [∀ i, MeasurableSingletonClass (Ω i)]

theorem pmf_pi (hf : ∀ i, Weight (f i)) (h : ∀ i, HasSum (f i) 1)
    (Q : (∀ i, Ω i) → Prop) :
    (Measure.pi (fun i ↦ (asPMF (hf i) (h i)).toMeasure)).real {z | Q z} =
      prob (massProduct f) Q := by
  have hu : HasSum (massProduct f) 1 := by
    simpa only [prod_const_one] using! dependent_mass (fun i ↦ (hf i).pos) h
  have he : Measure.pi (fun i ↦ (asPMF (hf i) (h i)).toMeasure) =
      (asPMF (weight_product hf) hu).toMeasure := by
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [Measure.pi_singleton,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    refine Eq.trans ?_ (ENNReal.ofReal_prod_of_nonneg (s := univ)
      (f := fun i ↦ f i (z i)) (fun i _ ↦ (hf i).pos _)).symm
    exact prod_congr rfl fun i _ ↦ PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  rw [he,asPMF_real]

/-- The selected quotient maps work simultaneously for all countable weights,
including measures whose total mass is not explicitly known. -/
theorem weighted_scheme [DecidableEq I] (hφ : Function.Surjective φ) :
    ∃ r : ∀ i, PolynomialVisits.Row (J i),
    ∀ {Ξ : I → Type x} [∀ i, MeasurableSpace (Ξ i)] [∀ i, Countable (Ξ i)]
      [∀ i, MeasurableSingletonClass (Ξ i)] (u : ∀ i, Ξ i → ℝ)
      (X : ∀ i, Ξ i → J i → ℤ) (E : ∀ i, Ξ i → Prop) {a : I → ℝ} {t : ℝ},
      (∀ i, Weight (u i)) → 1 ≤ t → (∀ i, 0 ≤ a i) →
      (∀ i, ∀ k, t^(r i).d * prob (u i) (fun b ↦ E i b ∧ (r i).map (X i b) = k) ≤ a i) →
      ∀ k, t^Fintype.card κ * prob (massProduct u)
        (fun z ↦ (∀ i, E i (z i)) ∧ φ (joinBlocks (fun i ↦ X i (z i))) = k) ≤ ∏ i, a i := by
  obtain ⟨r,hr⟩ := projection_scheme.{u,x,v,w} hφ
  refine ⟨r,?_⟩
  intro Ξ _ _ _ u X E a t hu ht ha hb k
  let d := fun i ↦ ∑' x, u i x
  by_cases hd : ∀ i, 0 < d i
  · let f := fun i (b : Ξ i) ↦ u i b / d i
    have hs (i) : HasSum (f i) 1 := by
      have hh := (hu i).sum.hasSum.div_const (d i)
      change HasSum (f i) (d i / d i) at hh
      rwa [div_self (hd i).ne'] at hh
    have hw (i) : Weight (f i) :=
      Weight.of_sum (fun x ↦ div_nonneg ((hu i).pos x) (hd i).le) (hs i)
    let μ := fun i ↦ (asPMF (hw i) (hs i)).toMeasure
    have hh := hr μ X (fun i ↦ {b | E i b}) (a := fun i ↦ a i / d i) ht
      (fun i ↦ div_nonneg (ha i) (hd i).le)
    have hh' (i) (k) :
        t ^ (r i).d * (μ i).real {b | b ∈ {b | E i b} ∧ (r i).map (X i b) = k} ≤
          a i / d i := by
      unfold μ
      rw [asPMF_real]
      change _ * prob (fun b ↦ u i b / d i) _ ≤ _
      rw [prob_scale,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (hb i k) (hd i).le
    have he := hh hh' k
    unfold μ at he
    rw [pmf_pi,prod_div_distrib] at he
    have hm : massProduct f = fun z ↦ massProduct u z / ∏ i, d i := by
      funext z
      simp only [massProduct,f,prod_div_distrib]
    rw [hm,prob_scale,←mul_div_assoc] at he
    exact (div_le_div_iff_of_pos_right (prod_pos fun i _ ↦ hd i)).mp he
  push Not at hd
  obtain ⟨i,hi⟩ := hd
  have hz : ∀ z, massProduct u z = 0 := by
    intro z
    have he : u i (z i) ≤ d i := (hu i).sum.le_tsum (z i) fun x _ ↦ (hu i).pos x
    exact prod_eq_zero (mem_univ i) (le_antisymm (he.trans hi) ((hu i).pos (z i)))
  rw [prob_zero (fun z _ ↦ hz z),mul_zero]
  exact prod_nonneg fun i _ ↦ ha i

end Blocks

end
end
end PolynomialVisits
