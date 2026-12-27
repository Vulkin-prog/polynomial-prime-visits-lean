module

public import PolynomialVisits.BlockDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for a large discrepancy once, across the full projection -/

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

def extraCost (c : Constants I) (B R D₀ : ℝ) :=
  D₀ + ∑ i, baseCost (c.roots i) R * c.roots i * (8*B+12)

omit [Nonempty I] [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem extraCost_nonneg (c : Constants I) (hb : 1 ≤ B) (hD : 0 ≤ D₀)
    (hc : ∀ i, 0 ≤ c.roots i) : 0 ≤ extraCost c B R D₀ :=
  add_nonneg hD (sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (baseCost_pos ..).le (hc i)) (by linarith))

def latePeak (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I)
    (κ : Type*) [Fintype κ] (σ B R D₀ : ℝ) :=
  diffCost J c σ B * chargeCost (Fintype.card κ) (4 * jointRate J σ B) (extraCost c B R D₀)

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem latePeak_nonneg (hσ : 0 < σ) (hb : 1 ≤ B) :
    0 ≤ latePeak J c κ σ B R D₀ :=
  mul_nonneg (diffCost_nonneg ..)
    (chargeCost_nonneg (mul_pos (by norm_num) (jointRate_pos J hσ hb)) ..)

include D hI ht ht' hx hx' in
omit [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem Prepared.late (κ : Type*) [Fintype κ] {b : ℝ} (hD : 0 ≤ D₀) (hb : b ≤ D₀*t) :
    exp (b - fullK P s L M B t m θ) *
      (√t ^ Fintype.card κ * prob G.coupled (fun z ↦ t^2 ≤ totalD P s L M B z)) ≤
      latePeak J c κ σ B R D₀ * loss (jointRate J σ B) x₀ := by
  have h32 := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  have he := D.dtail G (sq_nonneg t) (by nlinarith : t^2 ≤ M^2)
  have hc := mul_pos (by norm_num : (0:ℝ) < 4) (jointRate_pos J D.sigma D.base)
  have hu := diffCost_nonneg J c σ B
  have hh : √t ≤ 2*(t^2)+1 := by
    refine le_trans (b := t) (le_of_sq_le_sq (by rw [sq_sqrt (by linarith)]; nlinarith)
      (by linarith)) (by nlinarith)
  have hn : 0 ≤ extraCost c B R D₀ := by
    exact extraCost_nonneg c D.base hD fun i ↦ (D.data i).sample.scale.roots.pos
  have hz' : exp (b - fullK P s L M B t m θ) ≤
      exp (extraCost c B R D₀ * t^2) := by
    have hl := D.cumulant_lower hI ht ht'
    rw [exp_le_exp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by nlinarith : t ≤ t^2) hn)
    unfold extraCost
    linarith
  refine (mul_le_mul hz' (mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg _) hh _) he
    (G.coupled_weight.prob_nonneg _) (by positivity)) (mul_nonneg (by positivity)
    (G.coupled_weight.prob_nonneg _)) (exp_pos _).le).trans ?_
  rw [mul_left_comm _ (diffCost ..), mul_left_comm _ (diffCost ..),latePeak,mul_assoc]
  have hw := charge_loss hc hn hx hx' (Fintype.card κ)
  have hf' := le_of_lt (remainderRate_pos (half_pos hc))
  have ht' := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hf' (sq_nonneg t)))
  rw [show 4 * jointRate J σ B / 4 = jointRate J σ B by ring] at hw
  exact mul_le_mul_of_nonneg_left (hw.trans
    (mul_le_of_le_one_right (mul_nonneg (chargeCost_nonneg hc ..) (exp_pos _).le) ht')) hu

end Blocks

end
end
end PolynomialVisits
