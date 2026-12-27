module

public import PolynomialVisits.History
public import PolynomialVisits.ShortModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent future increments relative to the entire discrete past -/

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

def scalarPath (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B T : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ))
    (side : Bool) (i : ℕ) (z : Plans J L M B) :=
  planLevel P s L M B (T+i) m φ side z ()

def readSlice {U W : Finset ℕ} (h : U ⊆ W) (L t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (y : Records J W) :=
  φ (joinBlocks fun i ↦ cutSum L t (Valuations.score (m i)) (project h (y i))) ()

omit [Fintype I] [∀ i, Fintype (J i)] in
theorem readSlice_history {U W : Finset ℕ} (h : U ⊆ W) (hW : W ⊆ observed L M B)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (z : Plans J L M B) :
    readSlice h L t m φ (history hW z) = sliceLevel L M B t m φ (h.trans hW) z () := rfl

include D in
theorem Prepared.path_independent (hij : i < j) (hj : T+j ≤ M)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) :
    IndepFun (Short.past (scalarPath P s L M B T m φ false) i)
      (scalarPath P s L M B T m φ false j - scalarPath P s L M B T m φ false i) G.pathLaw := by
  have hL : 0 < L := zero_lt_one.trans_le D.length
  have he := observed_mono (B := B) hL hj
  have hh := observed_mono (B := B) hL (add_le_add_right (Nat.cast_le.mpr hij.le : (i:ℝ) ≤ j) T)
  have hT := hh.trans he
  have hu : observed L (T+j) B \ observed L (T+i) B ⊆ observed L M B \ observed L (T+i) B :=
    sdiff_subset_sdiff he Subset.rfl
  have ha (a : Fin (i+1)) : observed L (T+a.val) B ⊆ observed L (T+i) B :=
    observed_mono hL (add_le_add_right (Nat.cast_le.mpr (by omega)) T)
  let f (z : Records J (observed L (T+i) B)) (a : Fin (i+1)) :=
    readSlice (ha a) L (T+a.val) m φ z
  let g := readSlice hu L (T+j) m φ
  have h₁ := (D.history_indep G hT).comp (Measurable.of_discrete (f := f))
    (Measurable.of_discrete (f := g))
  have h₂ : f ∘ history hT = Short.past (scalarPath P s L M B T m φ false) i := by
    funext z a
    unfold Function.comp f
    rw [readSlice_history,slice_eq (P := P) (s := s)]
    rfl
  have h₃ : g ∘ history sdiff_subset =
      scalarPath P s L M B T m φ false j - scalarPath P s L M B T m φ false i := by
    funext z
    unfold Function.comp g
    rw [readSlice_history,slice_diff (P := P) (s := s) hh he]
    rfl
  rwa [h₂,h₃] at h₁

end Blocks

end
end
end PolynomialVisits
