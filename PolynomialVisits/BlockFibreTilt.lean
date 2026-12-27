module

public import PolynomialVisits.BlockThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local bounds under exponential changes of law that mix independent families -/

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

variable [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ]
  {R δ x₀ D₀ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ}
  {r : ∀ i, PolynomialVisits.Row (J i)}
  {l : ∀ i, Fin (r i).d → J i → ℤ}

variable [Nonempty I]
  (hs : WeightedScheme (Pair J L M B) φ r) (hl : ∀ i, Lifts (r i).map (l i))
  (hI : Inside L t (joinBlocks m) θ R δ)

variable (ht : threshold J c σ B R δ ≤ t) (ht' : t ≤ M)
  (hx : 0 ≤ x₀) (hx' : x₀ ≤ t^2)
  (hY : Inside L t (joinBlocks m) (angle φ y) R δ)

def jointPeak {r : ∀ i, PolynomialVisits.Row (J i)} (c : Constants I)
    (l : ∀ i, Fin (r i).d → J i → ℤ) (σ B R δ : ℝ) :=
  Fintype.card I * ∏ i, rowCost (r := r) c l σ B R δ i

def jointRate (J : I → Type*) [∀ i, Fintype (J i)] (σ B : ℝ) :=
  commonRate (rowRate J σ B)

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem jointPeak_nonneg (hσ : 0 < σ) (hb : 1 ≤ B) :
    0 ≤ jointPeak (r := r) c l σ B R δ :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ ↦ rowCost_nonneg hσ hb i)

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem jointRate_pos (J : I → Type*) [∀ i, Fintype (J i)] (hσ : 0 < σ) (hb : 1 ≤ B) :
    0 < jointRate J σ B := common_pos _ (rowRate_pos J hσ hb)

include D hs hl hI ht ht' hx hx' in
omit [DecidableEq κ] in
theorem Prepared.tilted_fibre (actualSide : Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (massProduct (G.tilt t m θ actualSide))
      (fun z ↦ (∀ i, allowedAt P s L M B t actualSide i (z i)) ∧
        planLevel P s L M B t m φ actualSide z = k ∧ x₀ ≤ totalD P s L M B z) ≤
      jointPeak (r := r) c l σ B R δ * loss (jointRate J σ B) x₀ := by
  have h32 := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  exact hs.tails (X := planCount P s L M B t m actualSide)
    (U := errorsAt P s L M B) (E := allowedAt P s L M B t actualSide)
    (D.tilt_weight G hI actualSide) (one_le_sqrt.mpr (by linarith))
    (rowCost_nonneg (c := c) (l := l) (r := r) (R := R) (δ := δ) D.sigma D.base)
    (rowRate_pos J D.sigma D.base) (fun i z ↦ distance_nonneg (listing (P i) (s i) _ z.1) z.2)
    (D.tilted_row G hl hI ht ht' actualSide) hx hx' k

include D hs hl ht ht' hx hx' hY in
omit [DecidableEq κ] in
theorem Prepared.short_fibre (actualSide : Bool) (k : κ → ℤ) :
    exp (toRealVec k ⬝ᵥ y - fullK P s L M B t m (angle φ y)) *
      (√t ^ Fintype.card κ * prob G.coupled
        (fun z ↦ (∀ i, allowedAt P s L M B t actualSide i (z i)) ∧
          planLevel P s L M B t m φ actualSide z = k ∧ x₀ ≤ totalD P s L M B z)) ≤
      jointPeak (r := r) c l σ B R δ * loss (jointRate J σ B) x₀ := by
  have he := D.tilted_fibre G hs hl hY ht ht' hx hx' actualSide k
  rw [G.level_weight t m y φ actualSide k _ (fun z hz ↦ hz.2.1),mul_left_comm] at he
  exact he

end Blocks

end
end
end PolynomialVisits
