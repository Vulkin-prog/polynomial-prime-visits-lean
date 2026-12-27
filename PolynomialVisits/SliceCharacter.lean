module

public import PolynomialVisits.BlockPools
public import PolynomialVisits.BlockLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Characteristic functions of arbitrary prime slices in the coupled model -/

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

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

variable {τ w₀ d₀ C₀ : ℝ} {costs : I → ℝ} {T : Finset ℕ}
    {l : κ → (Σ i, J i) → ℤ}

def sliceLevel (L M B t : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (hT : T ⊆ observed L M B) (z : Plans J L M B) :=
  φ (joinBlocks fun i ↦ cutSum L t (Valuations.score (m i)) (project hT (z i).2))

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem one_slice_char {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
    {m : ι → Bool} {θ : ι → ℝ} {E W : Finset ℕ}
    (G : Valuations.Matched P s E W) (Q : Pool P s L t m θ T A R δ τ d₀ w₀)
    (hT : T ⊆ W) (ξ : ι → ℝ) :
    charValue (G.bias L t m θ) (fun z ↦ potential L t m ξ (project hT z.2)) =
      poolChar P s L t m θ T ξ := by
  have ha := Q.room.admitted G.prime
  rw [char_pull (G.bias_weight Q.roots Q.room) Prod.snd
    (fun a ↦ potential L t m ξ (project hT a)) (G.bias_model Q.roots Q.room)]
  exact (char_pull (ha.weight Q.roots s) (project hT) (potential L t m ξ)
    (funext (ha.project_list Q.roots hT s))).trans
      (active_character Q.roots Q.room Q.prime Q.active ξ)

theorem Pools.character (Q : Pools P s L t m θ T c R δ τ costs w₀)
    (hT : T ⊆ observed L M B) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :
    charValue (massProduct (G.tilt t m θ false))
      (fun z ↦ toRealVec (sliceLevel L M B t m φ hT z) ⬝ᵥ y) =
      wholeChar P s L t m θ T φ y := by
  let f (i : I) (z : Pair J L M B i) :=
    potential L t (m i) (sectionAt (angle φ y) i) (project hT z.2)
  have he : (fun z ↦ toRealVec (sliceLevel L M B t m φ hT z) ⬝ᵥ y) =
      fun z ↦ ∑ i, f i (z i) := by
    funext z
    rw [sliceLevel,←realImage_int,angle_dot,Fintype.sum_sigma]
    rfl
  have hw : ∀ i, Weight (G.tilt t m θ false i) :=
    fun i ↦ (G.plans i).bias_weight (Q.pool i).roots (Q.pool i).room
  rw [he,char_product hw f,wholeChar]
  exact prod_congr rfl fun i _ ↦ one_slice_char (G.plans i) (Q.pool i) hT _

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem inside_zero {ι : Type*} [Fintype ι] (L t : ℝ) (m : ι → Bool) :
    Inside L t m 0 0 (1/4) := by
  refine ⟨by simp [tiltRadius],by norm_num,le_rfl,fun p hp _ ↦ ?_⟩
  have hh : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast hp.one_le)
  simp only [lambdaPlus,Pi.zero_apply,max_self,ite_self,sum_const_zero]
  exact mul_nonneg (by norm_num) hh

include D in
omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem Prepared.tilt_zero (t : ℝ) (m : ∀ i, J i → Bool) :
    massProduct (G.tilt t m 0 false) = G.coupled := by
  have he : fullK P s L M B t m 0 = 0 := by
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun p _ ↦ ?_
    have hp := (mem_observed.mp p.2).1
    have hi : change (P i) (s i) p.val (primeBias L t (m i) (sectionAt 0 i) p.val) =
        exactMass (P i) (s i) p.val := by
      have hh : sectionAt (J := J) (0 : (Σ i, J i) → ℝ) i = 0 := rfl
      funext u
      simp [change,primeBias,hh]
    rw [primeK,normalization,hi,((D.data i).sample.scale.roots.exact_law hp (s i)).tsum_eq,log_one]
  funext z
  simp [G.tilt_formula,he]

section
omit [DecidableEq I] [∀ i, DecidableEq (J i)]

theorem active_sum {ι : Type*} {D : Type*} [AddCommGroup D] (F : ℕ → (ι → ℕ) → D)
    (x : observed L M B → ι → ℕ) (h : observed L t B ⊆ observed L M B) :
    cutSum L t F x = ∑ p : observed L t B, F p (project h x p) := by
  rw [cutSum,split_sum h]
  have h₀ : (∑ p : ↥(observed L M B \ observed L t B),
      project (show observed L M B \ observed L t B ⊆ observed L M B from sdiff_subset)
        (fun p ↦ if cutAt (exp L) t < (p.val:ℝ) then F p (x p) else 0) p) = 0 := by
    refine sum_eq_zero fun p _ ↦ ?_
    obtain ⟨hp,hq⟩ := mem_sdiff.mp p.2
    obtain ⟨hp',_,hu⟩ := mem_observed.mp hp
    exact ite_eq_right fun hw ↦ hq (mem_observed.mpr ⟨hp',hw,hu⟩)
  rw [h₀,add_zero]
  exact sum_congr rfl fun p _ ↦ ite_eq_left (mem_observed.mp p.2).2.1

omit [Fintype I] [∀ i, Fintype (J i)] [Fintype κ] in
theorem slice_eq (hT : observed L t B ⊆ observed L M B)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) :
    sliceLevel L M B t m φ hT = planLevel P s L M B t m φ false := by
  funext z
  apply congrArg φ
  apply congrArg joinBlocks
  funext i
  change _ = cutSum L t (Valuations.score (m i)) (z i).2
  rw [active_sum _ _ hT,cutSum]
  exact sum_congr rfl fun p _ ↦ ite_eq_left (mem_observed.mp p.2).2.1

/-- Partition before specializing the sets of primes or the target group.
This keeps the cancellation identity independent of the two cutoff formulas. -/
theorem subtract_subset {ι D : Type*} [AddCommGroup D] {U V W : Finset ℕ}
    (hu : U ⊆ V) (ht : V ⊆ W) (F : ℕ → (ι → ℕ) → D) (x : W → ι → ℕ) :
    (∑ p : ↥(V \ U), F p (project (sdiff_subset.trans ht) x p)) =
      (∑ p : V, F p (project ht x p)) - ∑ p : U, F p (project (hu.trans ht) x p) := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact (split_sum hu (fun p ↦ F p (project ht x p))).symm

theorem cutSum_difference {ι D : Type*} [AddCommGroup D] {u : ℝ}
    (hu : observed L u B ⊆ observed L t B) (ht : observed L t B ⊆ observed L M B)
    (F : ℕ → (ι → ℕ) → D) (x : observed L M B → ι → ℕ) :
    cutSum L t F (project (sdiff_subset.trans ht : observed L t B \ observed L u B ⊆ _) x) =
      cutSum L t F x - cutSum L u F x := by
  rw [active_sum F x ht, active_sum F x (hu.trans ht), ← subtract_subset hu ht, cutSum]
  exact sum_congr rfl fun p _ ↦ ite_eq_left (mem_observed.mp (mem_sdiff.mp p.2).1).2.1

omit [Fintype I] [∀ i, Fintype (J i)] [Fintype κ] in
theorem slice_diff {u : ℝ} (hu : observed L u B ⊆ observed L t B)
    (ht : observed L t B ⊆ observed L M B) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (z : Plans J L M B) :
    sliceLevel L M B t m φ (sdiff_subset.trans ht : observed L t B \ observed L u B ⊆ _) z =
      planLevel P s L M B t m φ false z - planLevel P s L M B u m φ false z := by
  rw [sliceLevel,planLevel,planLevel,←map_sub]
  apply congrArg φ
  have he (i : I) : cutSum L t (Valuations.score (m i))
      (project (sdiff_subset.trans ht : observed L t B \ observed L u B ⊆ _) (z i).2) =
      planCount P s L M B t m false i (z i) - planCount P s L M B u m false i (z i) := by
    exact cutSum_difference hu ht (Valuations.score (m i)) (z i).2
  funext ⟨i,j⟩
  exact congrFun (he i) j

end

end Blocks

end
end
end PolynomialVisits
