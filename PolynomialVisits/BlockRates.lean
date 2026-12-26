module

public import PolynomialVisits.BlockEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear targets and observed means for simultaneous Stein estimates -/

namespace PolynomialVisits.Blocks
open Finset Filter Real Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
  (hg : grid S n M α) (he : admissible P s S A L α)
variable (G : Coupling P s v₀ N L M B)

def targets (P : ∀ i, J i → ℤ[X]) (j : ℕ) :=
  joinBlocks fun i ↦ targetRate (P i) j

def window (P : ∀ i, J i → ℤ[X]) (c : Constants I) (σ B : ℝ) :=
  allowance P c + center J c σ B

omit [Fintype I] [∀ i, Fintype (J i)] in
theorem targets_real (P : ∀ i, J i → ℤ[X]) (j : ℕ) (p : Σ i, J i) :
    (targets P j p:ℝ) = slopes P p * j :=
  targetRate_real _ _ _

omit [Fintype I] [∀ i, Fintype (J i)] in
theorem pos_all (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (L M B α : ℝ) (m : ∀ i, J i → Bool) (j : ℕ) (z : ∀ i, Source J L M B i) (p) :
    0 ≤ actuals P s L M B α m j z p :=
  shifted_nonnegative (P p.1) (s p.1) L α (m p.1) j (z p.1) p.2

include D hg in
theorem Prepared.law_matched (m : ∀ i, J i → Bool) (j : ℕ) (hj : j ∈ S) :
    PolynomialVisits.Matched (lawGrid G.measure (actuals P s L M B α m j))
      (means P s v₀ N L M B α m j) := by
  rw [D.law hg G m hj]
  exact D.matched m j

include D hg in
theorem Prepared.target (hj : j ∈ S) :
    LinearRange (slopes P) (targets P j) j (ceiling P) (allowance P c) := by
  obtain ⟨G'⟩ := D.coupling
  have hh := (D.observations hg G').linear j hj
  refine ⟨hh.start,hh.pos,hh.slope,hh.bound,?_⟩
  intro i
  rw [targets_real,sub_self,abs_zero]
  exact hh.pos

include D hg in
theorem Prepared.empirical (m : ∀ i, J i → Bool) (j : ℕ) (hj : j ∈ S) :
    LinearRange (slopes P) (means P s v₀ N L M B α m j) j (ceiling P) (window P c σ B) := by
  obtain ⟨G'⟩ := D.coupling
  have hh := (D.observations hg G').linear j hj
  refine ⟨hh.start,add_nonneg hh.pos (sum_nonneg fun _ _ ↦ abs_nonneg _),hh.slope,hh.bound,?_⟩
  intro i
  unfold window
  rw [add_comm]
  exact (abs_sub_le _ (rates P L B α i j:ℝ) _).trans
    (add_le_add (D.means_close hg m hj i) (hh.close i))

include D hg in
theorem Prepared.ratio (m : ∀ i, J i → Bool) (j : ℕ) (h : j ∈ S) (i : Σ i, J i) :
    0 < (targets P j i:ℝ) ∧
    (means P s v₀ N L M B α m j i:ℝ) ≤ (ceiling P + window P c σ B) * (targets P j i:ℝ) := by
  have hb := D.empirical hg m j h
  have hx : (j:ℝ) ≤ targets P j i := by
    rw [targets_real]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (hb.slope i)
  exact ⟨zero_lt_one.trans_le (hb.start.trans hx),(hb.upper i).trans
    (mul_le_mul_of_nonneg_left hx (by linarith [ceiling_ge P,hb.pos]))⟩

def late (S : Finset ℕ) (a : ℕ) := S.filter fun j ↦ a ≤ j

theorem late_subset : late S a ⊆ S := filter_subset ..

theorem early_subset : S \ late S a ⊆ range a := by
  intro j hj
  obtain ⟨hj,hh⟩ := mem_sdiff.mp hj
  exact mem_range.mpr (lt_of_not_ge (fun h ↦ hh (mem_filter.mpr ⟨hj,h⟩)))

include D hg in
theorem Prepared.near (h : 64 ≤ a) (hs : S ⊆ Icc a n) :
    NearRates (rates P L B α) (targets P) S (1/8) (allowance P c) := by
  obtain ⟨G'⟩ := D.coupling
  have ho := D.observations hg G'
  refine ⟨allowance_nonneg ..,fun j hj ↦ ?_,fun j hj i ↦ ?_,fun j hj i ↦ ?_⟩
  · have hh : (64:ℝ) ≤ j := by exact_mod_cast h.trans (mem_Icc.mp (hs hj)).1
    linarith
  · have hh := mul_le_mul_of_nonneg_right ((ho.linear j hj).slope i) (Nat.cast_nonneg (α := ℝ) j)
    rw [targets_real]
    linarith
  · rw [targets_real,abs_sub_comm]
    exact (ho.linear j hj).close i

end
end
end PolynomialVisits.Blocks
