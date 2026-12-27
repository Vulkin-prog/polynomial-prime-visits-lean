module

public import PolynomialVisits.BlockApproximation
public import PolynomialVisits.ArrivalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coupled projected Poisson variables form a walk from the empty band -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations Occupation
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

omit [Fintype I] in
theorem atTime_zero (J : I → Type u) [∀ i, Fintype (J i)] (hb : 1 ≤ B)
    (z : ∀ i, Source J L M B i) : atTime J L M B (-log B) z = 0 := by
  have he : active (observed L M B) L (-log B) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    have ht := (mem_filter.mp hp).2
    rw [cutAt,rpow_def_of_pos (exp_pos _),neg_neg,exp_log (zero_lt_one.trans_le hb),
      log_exp] at ht
    exact ht.not_ge (mem_observed.mp p.2).2.2
  funext p
  change poissonAt L (-log B) (z p.1) p.2 = 0
  rw [poissonAt_eq,he,Valuations.block,sum_empty]
  rfl

omit [Fintype I] in
theorem atTime_mono (hL : 0 < L) {x y : ℝ} (h : x ≤ y) (z : ∀ i, Source J L M B i) :
    atTime J L M B x z ≤ atTime J L M B y z := by
  intro p
  change poissonAt L x (z p.1) p.2 ≤ poissonAt L y (z p.1) p.2
  rw [poissonAt_eq,poissonAt_eq,Valuations.block,Valuations.block]
  simp only [Finset.sum_apply]
  exact sum_le_sum_of_subset (active_mono _ hL h)

omit [Fintype I] [Fintype κ] in
theorem atTime_project (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (j : ℕ) (z : ∀ i, Source J L M B i) :
    φ (asInt (atTime J L M B j z)) = modelAt φ (arrivals J L M B 0) j z := by
  change φ _ = φ _
  congr 1
  funext p
  change ((atTime J L M B (↑j) z p:ℕ):ℤ) = ((atTime J L M B (↑j+0) z p:ℕ):ℤ)
  rw [add_zero]

omit [Fintype κ] in
include D in
theorem Prepared.walk [Nonempty I] (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (T : ℕ) :
    Walk G.measure T (modelAt φ (arrivals J L M B 0)) := by
  intro q t ht
  obtain ⟨hp,hq⟩ := mem_ordered.mp ht
  let a (i : Fin q) := if prior t i = 0 then -log B else ((prior t i:ℕ):ℝ)
  let b (i : Fin q) := (t i:ℝ)
  have he {i j : Fin q} (hij : i < j) : b i ≤ a j := by
    have hu := before_le hq hij
    dsimp [a,b]
    rw [ite_eq_right (ne_of_gt ((hp i).1.trans_le hu))]
    exact_mod_cast hu
  have hi := (D.approximation G 0).increments q a b fun i j hij ↦
    (lt_or_gt_of_ne hij).imp he he
  let f (z : (Σ i, J i) → ℕ) := φ (asInt z)
  have hf := hi.comp (fun _ ↦ f) (fun _ ↦ Measurable.of_discrete)
  convert! hf using 1
  funext i z
  change _ = φ (asInt (atTime J L M B (b i) z - atTime J L M B (a i) z))
  have ha : a i ≤ b i := by
    dsimp [a,b]
    split
    · exact (neg_nonpos.mpr (log_nonneg D.base)).trans (Nat.cast_nonneg _)
    · exact_mod_cast (prior_lt hq (fun j ↦ (hp j).1) i).le
  have hm := atTime_mono (zero_lt_one.trans_le D.length) ha z
  have ht' : asInt (atTime J L M B (b i) z - atTime J L M B (a i) z) =
      asInt (atTime J L M B (b i) z) - asInt (atTime J L M B (a i) z) := by
    funext p
    exact Int.ofNat_sub (hm p)
  rw [ht',map_sub,Pi.sub_apply]
  dsimp only [b,a,startAt]
  rw [atTime_project]
  split
  · rw [atTime_zero _ D.base]
    have h0 : asInt (0 : (Σ i, J i) → ℕ) = 0 := by ext; simp [asInt]
    rw [h0,map_zero]
    simp
  · rw [atTime_project]

end Blocks

end
end
end PolynomialVisits
