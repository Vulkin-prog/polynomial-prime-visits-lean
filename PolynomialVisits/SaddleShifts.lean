module

public import PolynomialVisits.SaddleComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local smoothness in the original measure without differentiating the saddle weight -/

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
variable [Nonempty I]

variable [DecidableEq κ] (hl : Lifts φ l)
variable {K : Set (κ → ℝ)} {k k' : κ → ℤ} {V₀ C E U x₀ : ℝ}

def FirstLevel (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (k : κ → ℤ)
    (E d C : ℝ) :=
  PointBound G.coupled (planLevel P s L M B t m φ true) (planLevel P s L M B t m φ false)
    (totalD P s L M B) (columnBudget φ) E t d C k (saddleWeight P s L M B t m φ y k) ∧
  ∀ k' : κ → ℤ, √t *
    |prob G.coupled (fun z ↦ planLevel P s L M B t m φ false z = k) -
      exp ((toRealVec k' - toRealVec k) ⬝ᵥ y) *
      prob G.coupled (fun z ↦ planLevel P s L M B t m φ false z = k')| ≤
      tiltRadius (toRealVec k' - toRealVec k) * C * saddleWeight P s L M B t m φ y k

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] [DecidableEq κ] in
theorem undo_shift {x a b u v H p q r : ℝ} (hu : 0 < u) (hv : 0 < v) (hr : 0 ≤ r)
    (hc : H*v ≤ C)
    (he : x * (u * |exp a * p - exp b * q|) ≤ r * H) :
    x * |p - exp (b-a)*q| ≤ r*C*(exp (-a)/(u*v)) := by
  have hh : exp a * p - exp b * q = exp a * (p-exp (b-a)*q) := by
    rw [mul_sub,←mul_assoc (exp a) (exp _),←exp_add,add_sub_cancel]
  rw [hh,abs_mul,abs_of_pos (exp_pos _)] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hr)
    (by positivity : 0 ≤ exp (-a)/(u*v)))
  apply le_of_mul_le_mul_left _ (mul_pos hu (exp_pos a))
  refine le_trans (le_of_eq ?_) (he.trans (le_of_eq ?_))
  · ring
  · rw [exp_neg]
    field_simp

include D hl in
theorem Prepared.saddle_shift (ht : poolClock J c B 0 ≤ t) (ht' : t ≤ M)
    (hY : Inside L t (joinBlocks m) (angle φ y) R δ)
    (hc : kernelPrice κ (jointDecay J c R δ l) 1 * normalizer P φ y ≤ C)
    (k k' : κ → ℤ) :
    √t * |prob G.coupled (fun z ↦ planLevel P s L M B t m φ false z = k) -
      exp ((toRealVec k' - toRealVec k) ⬝ᵥ y) *
      prob G.coupled (fun z ↦ planLevel P s L M B t m φ false z = k')| ≤
      tiltRadius (toRealVec k' - toRealVec k) * C * saddleWeight P s L M B t m φ y k := by
  have he := (D.saddle_control G hl ht ht' hY).translation k k'
  rw [G.level_weight t m y φ false k _ (fun z hz ↦ hz),
    G.level_weight t m y φ false k' _ (fun z hz ↦ hz)] at he
  have ht₀ := zero_lt_one.trans_le ((poolClock_one ..).trans ht)
  have hh := undo_shift (by positivity) (normalizer_pos hl D.slopes_one y) (radius_pos _) hc he
  rw [sub_sub_sub_cancel_right,neg_sub] at hh
  rw [sub_dotProduct]
  exact hh

end Blocks

end
end
end PolynomialVisits
