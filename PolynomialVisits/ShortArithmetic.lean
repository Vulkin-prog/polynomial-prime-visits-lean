module

public import PolynomialVisits.ScalarSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The stronger short-window conclusions on the integer sample -/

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
variable (h₁ : Lifts φ₁ l₁) (hq : ModelReady P c B A C φ₁ l₁)
  (hw : poolClock J c B A ≤ T)
  (hu : 2000 / σ ≤ T) (hb : 8*lagScale φ₁ σ B b ≤ T)
  (hk : Short.Follows k n (realImage φ₁ (slopes P) ()) A) (ha : 0 ≤ A)

def ShortEstimates (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (E : Finset (I → ℕ)) (L B T : ℝ) (n : ℕ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (k : ℕ → ℤ) (b : ℤ) (U V : ℝ) :=
  (∑ i ∈ range n, |√(T+i)*scalarMass P s E L B (T+i) m φ (k i) -
    normalProfile φ (slopes P) (T+i) (Short.plain (k i))| ≤ U*n*Short.rate n) ∧
  ∀ F : (I → ℕ) → ℂ, (∀ x ∈ E, ‖F x‖ ≤ 1) →
    ∑ i ∈ range n, √(T+i)*‖scalarMean P s E L B (T+i) m φ F (k i) -
      scalarMean P s E L B (T+i) m φ F (k i+b)‖ ≤ V*n*Short.rate n

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem Coupling.restricted_mean (hL : 0 < L) (hi : T+i ≤ M) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (F : (I → ℕ) → ℂ) (k : ℕ → ℤ) :
    Short.line G.pathLaw (((cells P s v₀ N L M : Set (I → ℕ)).indicator F) ∘ sampled)
      (scalarPath P s L M B T m φ true) k i =
      scalarMean P s (cells P s v₀ N L M) L B (T+i) m φ F (k i) := by
  rw [G.path_mean hL hi]
  unfold scalarMean sampleMean
  congr 1
  exact sum_congr rfl fun x hx ↦ by simp [hx]

include G D hn ht ht' hc hs hl hz h₁ hq hw hu hb hk ha in
theorem Prepared.short (m : ∀ i, J i → Bool) :
    ShortEstimates P s (cells P s v₀ N L M) L B T n m φ₁ k b
      (Short.transferPrice C A (lagScale φ₁ σ B b) (faultPrice (r := r) c l σ B)+C)
      (Short.translationPrice C A (lagScale φ₁ σ B b) (faultPrice (r := r) c l σ B)) := by
  obtain ⟨Q⟩ := D.link G hn ht ht' hs hl hz hu hb m
  have H := D.regular G hn ht ht' hc h₁ hq hw m
  have hg := jointRate_pos J D.sigma D.base
  have hp := (Short.scale_one (budget_one φ₁) hg b).1
  have hL := zero_lt_one.trans_le D.length
  constructor
  · have hh := H.level_sum Q hp hk ha
      (fun i ↦ normalProfile φ₁ (slopes P) (T+i) (Short.plain (k i)))
      (fun i hi ↦ ((D.model_local G ht' hc h₁ hq hw hi m).2 (k i)).trans
        (Short.Calibrated.price hq))
    refine le_trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_)) hh
    rw [G.path_level hL ((earlier T (mem_range.mp hi)).trans ht')]
  intro F hF
  let f := (cells P s v₀ N L M : Set (I → ℕ)).indicator F
  have hf (z : Plans J L M B) : ‖(f ∘ sampled) z‖ ≤ 1 := by
    unfold Function.comp f Set.indicator
    split
    · exact hF _ (by assumption)
    simp
  have hh := H.translation hf Q hp hk ha (Short.radius_shift hn (budget_one φ₁) hg b)
  unfold Short.Close at hh
  refine le_trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_)) hh
  have h := (earlier T (mem_range.mp hi)).trans ht'
  unfold f
  rw [G.restricted_mean hL h,G.restricted_mean hL h]

end Blocks

end
end
end PolynomialVisits
