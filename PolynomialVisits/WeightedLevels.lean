module

public import PolynomialVisits.FactorWeights
public import PolynomialVisits.BlockRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discrepancy tails on the fibres of an arbitrary joint lattice projection -/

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

def WeightedScheme (Ω : I → Type*) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (r : ∀ i, PolynomialVisits.Row (J i)) :=
  ∀ (u : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → J i → ℤ) (E : ∀ i, Ω i → Prop) {a : I → ℝ} {t : ℝ},
    (∀ i, Weight (u i)) → 1 ≤ t → (∀ i, 0 ≤ a i) →
    (∀ i, ∀ k, t^(r i).d * prob (u i) (fun b ↦ E i b ∧ (r i).map (X i b) = k) ≤ a i) →
    ∀ k, t^Fintype.card κ * prob (massProduct u)
      (fun z ↦ (∀ i, E i (z i)) ∧ φ (joinBlocks (fun i ↦ X i (z i))) = k) ≤ ∏ i, a i

theorem schemes [DecidableEq I] (hφ : Function.Surjective φ) :
    ∃ r : ∀ i, PolynomialVisits.Row (J i),
    ∀ (Ξ : I → Type x) [∀ i, MeasurableSpace (Ξ i)] [∀ i, Countable (Ξ i)]
      [∀ i, MeasurableSingletonClass (Ξ i)], WeightedScheme Ξ φ r := by
  obtain ⟨r,hr⟩ := weighted_scheme.{u,v,w,x} hφ
  exact ⟨r,fun _ _ _ _ ↦ hr⟩

theorem dominates [Nonempty I] {h : I → ℝ} {x : ℝ} (he : x ≤ ∑ i, h i) :
    ∃ i, x / Fintype.card I ≤ h i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ h univ_nonempty
  refine ⟨i,(div_le_iff₀ (by positivity)).mpr (he.trans ?_)⟩
  refine le_trans (sum_le_sum (fun j hj ↦ hi j hj)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

variable [Nonempty I] [DecidableEq I]
  (hs : WeightedScheme Ω φ r) (hf : ∀ i, Weight (f i)) (ht : 1 ≤ t)
  (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 < d i) (hu : ∀ i z, 0 ≤ U i z)
  (hp : ∀ i, ∀ y, 0 ≤ y → y ≤ u₀ → ∀ k,
    t^(r i).d * prob (f i) (fun z ↦ (E i z ∧ y ≤ U i z) ∧ (r i).map (X i z) = k) ≤
      w i * loss (d i) y)
  (hx : 0 ≤ x₀) (hx' : x₀ ≤ u₀)

def sliceAt (x : ℝ) (i j : I) := if j = i then x/Fintype.card I else 0

include hs hf ht hw hd hu hp hx hx' in
omit [∀ i, Fintype (J i)] in
theorem WeightedScheme.tails (k : κ → ℤ) :
    t^Fintype.card κ * prob (massProduct f)
      (fun z ↦ (∀ i, E i (z i)) ∧ φ (joinBlocks (fun i ↦ X i (z i))) = k ∧
        x₀ ≤ ∑ i, U i (z i)) ≤
      (Fintype.card I * ∏ i, w i) * loss (commonRate d) x₀ := by
  let Q := fun i ↦ fun z : ∀ i, Ω i ↦
    (∀ j, E j (z j) ∧ sliceAt x₀ i j ≤ U j (z j)) ∧
       φ (joinBlocks (fun j ↦ X j (z j))) = k
  have hw' := weight_product hf
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hn' := zero_lt_one.trans_le hn
  have h₀ : 0 ≤ t^Fintype.card κ := pow_nonneg (zero_le_one.trans ht) _
  refine (mul_le_mul_of_nonneg_left ((hw'.mono ?_).trans (hw'.finite_union univ Q)) h₀).trans ?_
  · intro z hz
    obtain ⟨i,hi⟩ := dominates (h := fun i ↦ U i (z i)) hz.2.2
    refine ⟨i,mem_univ _,fun j ↦ ⟨hz.1 j,?_⟩,hz.2.1⟩
    by_cases h : j = i
    · subst j
      simpa [sliceAt] using hi
    simp [sliceAt,h,hu]
  rw [mul_sum,mul_assoc (Fintype.card I:ℝ)]
  refine le_trans (sum_le_sum (g := fun _ ↦ (∏ i, w i) * loss (commonRate d) x₀) ?_)
    (by rw [sum_const,nsmul_eq_mul,card_univ])
  intro i _
  have hn₀ (j) : 0 ≤ sliceAt x₀ i j := by unfold sliceAt; split <;> positivity
  have hn₁ (j) : sliceAt x₀ i j ≤ u₀ := by
    unfold sliceAt
    split
    · exact (div_le_self hx hn).trans hx'
    exact hx.trans hx'
  refine le_trans (hs f X (fun j z ↦ E j z ∧ sliceAt x₀ i j ≤ U j z)
    hf ht (fun j ↦ mul_nonneg (hw j) (exp_pos _).le)
    (fun j ↦ hp j _ (hn₀ j) (hn₁ j)) k) ?_
  rw [prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ ↦ hw j)
  rw [prod_eq_single i]
  · rw [sliceAt,ite_eq_left rfl]
    exact loss_resize hn hx (by positivity) (common_pos d hd).le
      (by rw [mul_div_cancel₀ _ hn'.ne']) (common_mul d i)
  · intro j _ hj
    simp [sliceAt,hj]
  · simp

end Blocks

end
end
end PolynomialVisits
