module

public import PolynomialVisits.RarePaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single bounded displacement on every nonexceptional path -/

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

variable {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}
  {l₁ : Unit → (Σ i, J i) → ℤ} {T : ℝ} {i j : ℕ}
variable [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I]
  {C E : ℝ} {k : ℕ → ℤ} {b : ℤ}
variable (hn : 1 ≤ n) (ht : (n:ℝ) ≤ T) (ht' : T+(n-1:ℕ) ≤ M)
  (hc : Covered P s (observed L (T+(n-1:ℕ)) B) A)
variable {r : ∀ i, PolynomialVisits.Row (J i)} {x : ℝ}
  {l : ∀ i, Fin (r i).d → J i → ℤ}
  (hs : WeightedScheme (Pair J L M B) φ₁ r) (hl : ∀ i, Lifts (r i).map (l i))
  (hz : threshold J c σ B 0 (1/4) ≤ T)

def lag (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (L M B T x : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ))
    (z : Plans J L M B) :=
  if z ∈ fault P s L M B T x then 0 else
    planLevel P s L M B M m φ false z () - planLevel P s L M B M m φ true z ()

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem lag_eq (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ))
    (z : Plans J L M B) (hf : z ∉ fault P s L M B T x) (hi : T+i ≤ M) :
    scalarPath P s L M B T m φ true i z =
      scalarPath P s L M B T m φ false i z - lag P s L M B T x m φ z := by
  have hh (i : I) : ¬changed P s L M B T i (z i) := fun h ↦ hf (.inr ⟨i,h⟩)
  have he : planLevel P s L M B (T+i) m φ true z - planLevel P s L M B (T+i) m φ false z =
      planLevel P s L M B M m φ true z - planLevel P s L M B M m φ false z := by
    unfold planLevel
    rw [←map_sub,←map_sub]
    apply congrArg φ
    funext ⟨j,b⟩
    have hg : Valuations.gap (P j) (s j) L (T+i) (Valuations.score (m j)) (z j) =
        Valuations.gap (P j) (s j) L M (Valuations.score (m j)) (z j) :=
      Classical.byContradiction fun h ↦ hh j ⟨_,⟨le_add_of_nonneg_right (by positivity),hi⟩,_,h⟩
    exact congrFun hg b
  have ha := congrFun he ()
  rw [Pi.sub_apply,Pi.sub_apply] at ha
  unfold scalarPath lag
  rw [ite_eq_right hf]
  omega

omit [Nonempty I] in
theorem lag_le (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ))
    (z : Plans J L M B) (hx : 0 ≤ x) :
    |(lag P s L M B T x m φ z:ℝ)| ≤ columnBudget φ*x := by
  have hu := columnBudget_pos φ
  rw [lag]; split
  · rw [Int.cast_zero,abs_zero]; positivity
  rename_i h
  have hh := level_gap P s M m φ z ()
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] at hh
  rw [Int.cast_sub,abs_sub_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_of_not_ge (fun h' ↦ h (.inl h'))) hu.le)

def lagScale (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (σ B : ℝ) (b : ℤ) :=
  Short.scale (columnBudget φ) (jointRate J σ B) b

omit [Nonempty I] in
theorem budget_one (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) : 1 ≤ columnBudget φ :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ columnSize_nn ..)

include D ht' hn ht hz hs hl in
theorem Prepared.link (hu : 2000 / σ ≤ T) (hb : 8*lagScale φ₁ σ B b ≤ T)
    (m : ∀ i, J i → Bool) :
    Nonempty (Short.Link G.pathLaw (scalarPath P s L M B T m φ₁ false)
      (scalarPath P s L M B T m φ₁ true) T (faultPrice (r := r) c l σ B)
      (lagScale φ₁ σ B b) n) := by
  let x := Short.cutoff (columnBudget φ₁) (lagScale φ₁ σ B b) n
  have he := budget_one φ₁
  have hg := jointRate_pos J D.sigma D.base
  have hp := (Short.scale_one he hg b).1
  obtain ⟨hx,hx'⟩ := Short.cutoff_length hn he hp hb ht
  have hh := D.rare_paths G hn ht ht' hs hl hz hu hx.le hx' (Short.cutoff_tail hn he hg b) m
  refine ⟨⟨fault P s L M B T x,lag P s L M B T x m φ₁,?_,fun z hz ↦ ite_eq_left hz,
    fun z hf i hi ↦ lag_eq m φ₁ z hf ((earlier T hi).trans ht'),hh false,hh true⟩⟩
  intro z
  exact (lag_le (T := T) (P := P) (s := s) m φ₁ z hx.le).trans_eq
    (mul_div_cancel₀ _ (columnBudget_pos φ₁).ne')

end Blocks

end
end
end PolynomialVisits
