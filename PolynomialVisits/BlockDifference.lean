module

public import PolynomialVisits.BlockFibreTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discrepancy and simultaneous stabilization of all threshold differences -/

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

def diffCost (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B : ℝ) :=
  ∑ i, tailFactor (J i) (c.roots i) σ B

omit [DecidableEq I] [Nonempty I] [∀ i, DecidableEq (J i)] in
theorem diffCost_nonneg (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B : ℝ) :
    0 ≤ diffCost J c σ B := sum_nonneg fun _ _ ↦ le_trans (by norm_num) (tailFactor_ge ..)

include D hx in
omit [∀ i, DecidableEq (J i)] in
theorem Prepared.dtail (hM : x₀ ≤ M^2) :
    prob G.coupled (fun z ↦ x₀ ≤ totalD P s L M B z) ≤
      diffCost J c σ B * loss (4 * jointRate J σ B) x₀ := by
  let Q := fun i z ↦ x₀/Fintype.card I ≤ errorsAt P s L M B i z
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hn' := zero_lt_one.trans_le hn
  refine le_trans (G.coupled_weight.mono (fun z hz ↦
    dominates (h := fun i ↦ errorsAt P s L M B i (z i)) hz))
    ((union_probability (fun i ↦ (G.plans i).law_sum) (fun i ↦ (G.plans i).weight) Q).trans ?_)
  rw [diffCost,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have h := D.data i
  have he := h.sample.dtail (G.plans i) (D.samples i).bounded D.base h.size
    (D.samples i).cutoff (by positivity : 0 ≤ x₀/Fintype.card I)
    ((div_le_self hx hn).trans hM)
  refine he.trans (mul_le_mul_of_nonneg_left
    (loss_resize hn hx (by positivity)
      (mul_nonneg (by norm_num) (jointRate_pos J D.sigma D.base).le)
      (by rw [mul_div_cancel₀ _ hn'.ne']) ?_)
      (le_trans (by norm_num) (tailFactor_ge ..)))
  have hh := common_mul (rowRate J σ B) i
  unfold rowRate at hh
  unfold jointRate rowRate
  linarith only [hh]

def changed (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (i : I) (z : Pair J L M B i) :=
  ∃ r ∈ Set.Icc t M, ∃ F : ℕ → (J i → ℕ) → (J i → ℤ),
    Valuations.gap (P i) (s i) L r F z ≠ Valuations.gap (P i) (s i) L M F z

include D ht ht' in
omit [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem Prepared.same_all :
    prob G.coupled (fun z ↦ ∃ i, changed P s L M B t i (z i)) ≤
      Fintype.card I * 45 * exp (-(σ/2000 * t^2 * log (2+t))) := by
  refine le_trans (union_probability (fun i ↦ (G.plans i).law_sum)
    (fun i ↦ (G.plans i).weight) (changed P s L M B t)) ?_
  rw [mul_assoc (Fintype.card I:ℝ)]
  refine le_trans (sum_le_sum
    (g := fun _ ↦ 45 * exp (-(σ/2000 * t^2 * log (2+t)))) ?_)
    (by rw [sum_const,nsmul_eq_mul,card_univ])
  intro i _
  have h32 := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  have h₁ := (sieveThreshold_mono (D.data i).sample.regime.rate
    (show c.roots i ≤ tiltRoot (c.roots i) R δ from le_max_left ..)).trans
      (threshold_row ht i).2
  exact (D.data i).sample.sameshift (D := J i → ℤ) (G.plans i)
    D.base h32 ht' h₁ (D.samples i).cutoff

include D hI ht ht' in
omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem Prepared.cumulant_lower :
    -((∑ i, baseCost (c.roots i) R * c.roots i * (8*B+12)) * t) ≤
      fullK P s L M B t m θ := by
  have h32 := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  rw [sum_mul,←sum_neg_distrib]
  exact sum_le_sum fun i _ ↦ (D.data i).sample.active_lower
    (part_inside hI i) D.base (by linarith) ht'

end Blocks

end
end
end PolynomialVisits
