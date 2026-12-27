module

public import PolynomialVisits.BlockTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common constants for the tilted quotients of all families -/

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

def tiltRoot (C R δ : ℝ) := max C (tiltCost C R (ratioCap δ))

theorem tiltRoot_control (hc : 0 ≤ A) (R δ : ℝ) :
    tiltCost A R (ratioCap δ) ≤ 4 * tiltRoot A R δ := by
  have hh : A ≤ tiltRoot A R δ := le_max_left ..
  exact (le_max_right ..).trans (show tiltRoot A R δ ≤ 4 * tiltRoot A R δ by linarith)

def threshold (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B R δ : ℝ) :=
  max 32 (1/δ) + ∑ i, |peakTime (J i) (tiltRoot (c.roots i) R δ)
    σ (c.carriers i) B (c.rates i)|

omit [DecidableEq I] [Nonempty I] [∀ i, DecidableEq (J i)] in
theorem threshold_base (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B R δ : ℝ) :
    max 32 (1/δ) ≤ threshold J c σ B R δ :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)

omit [DecidableEq I] [Nonempty I] [∀ i, DecidableEq (J i)] in
theorem threshold_row (ht : threshold J c σ B R δ ≤ t) (i : I) :
    onset (J i) (tiltRoot (c.roots i) R δ) (c.carriers i) B (c.rates i) ≤ t ∧
    sieveThreshold (tiltRoot (c.roots i) R δ) (σ/2000) ≤ t^2 := by
  have h32 := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  have he : peakTime (J i) (tiltRoot (c.roots i) R δ) σ (c.carriers i) B (c.rates i) ≤ t := by
    refine le_trans (le_abs_self _) (le_trans ?_ ht)
    exact (single_le_sum (f := fun i ↦ |peakTime (J i) (tiltRoot (c.roots i) R δ)
      σ (c.carriers i) B (c.rates i)|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans
        (le_add_of_nonneg_left (le_trans (by norm_num) (le_max_left 32 _)))
  exact ⟨(max_le_iff.mp he).1,(max_le_iff.mp he).2.trans (by nlinarith)⟩

def rowCost {r : ∀ i, PolynomialVisits.Row (J i)} (c : Constants I)
    (l : ∀ i, Fin (r i).d → J i → ℤ) (σ B R δ : ℝ) (i : I) :=
  tiltPeak (l i) (tiltRoot (c.roots i) R δ) (c.roots i) R δ σ B +
    chargePeak (l i) (tiltRoot (c.roots i) R δ) (c.roots i) R δ σ B

omit [DecidableEq I] [Nonempty I] [∀ i, DecidableEq (J i)] [Fintype I] in
theorem rowCost_nonneg (hσ : 0 < σ) (hb : 1 ≤ B) (i : I) :
    0 ≤ rowCost (r := r) c l σ B R δ i :=
  add_nonneg (tiltPeak_nonneg _ _ _ _ _ hσ hb) (chargePeak_nonneg _ _ _ _ _ hσ hb)

def rowRate (J : I → Type*) [∀ i, Fintype (J i)] (σ B : ℝ) (i : I) :=
  tailRate (J i) σ B / 4

omit [DecidableEq I] [Nonempty I] [∀ i, DecidableEq (J i)] [Fintype I] in
theorem rowRate_pos (J : I → Type*) [∀ i, Fintype (J i)] (hσ : 0 < σ) (hb : 1 ≤ B) (i : I) :
    0 < rowRate J σ B i := div_pos (tailRate_pos _ hσ hb) (by norm_num)

def allowedAt (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (actualSide : Bool) (i : I) (z : Pair J L M B i) :=
  if actualSide then errorsAt P s L M B i z ≤ t^2 else True

variable (ht : threshold J c σ B R δ ≤ t) (ht' : t ≤ M)

include D hI in
omit [DecidableEq I] [Nonempty I] [∀ i, DecidableEq (J i)] in
theorem Prepared.tilt_weight (actualSide : Bool) (i : I) :
    Weight (G.tilt t m θ actualSide i) := by
  cases actualSide
  · exact (G.plans i).bias_weight (D.data i).sample.scale.roots (part_inside hI i)
  · exact (G.plans i).charged_weight ..

include D hl hI ht ht' in
omit [DecidableEq I] [Nonempty I] in
theorem Prepared.tilted_row (actualSide : Bool) (i : I) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ t^2)
    (k : Fin (r i).d → ℤ) :
    √t ^ (r i).d * prob (G.tilt t m θ actualSide i) (fun z ↦
      (allowedAt P s L M B t actualSide i z ∧ x ≤ errorsAt P s L M B i z) ∧
        (r i).map (planCount P s L M B t m actualSide i z) = k) ≤
      rowCost (r := r) c l σ B R δ i * loss (rowRate J σ B i) x := by
  obtain ⟨d,hd,hd'⟩ := (D.data i).carrier
  obtain ⟨h₀,h₁⟩ := threshold_row ht i
  let V := (D.data i).sample
  have hh := D.samples i
  have hI' := part_inside hI i
  have hj : c.roots i ≤ tiltRoot (c.roots i) R δ := le_max_left ..
  have hJ := tiltRoot_control V.scale.roots.pos R δ
  obtain ⟨h32,hδ⟩ := max_le_iff.mp ((threshold_base ..).trans ht)
  have he := tilt_room h32 (hh.cutoff.trans
    (cutAt_anti (one_lt_exp_iff.mpr V.regime.length) ht')) hI.slack hδ
  rw [rowCost,add_mul,rowRate]
  cases actualSide
  · have hm := V.tilted_model (G.plans i) hh.bounded (D.data i).rates hd
      (D.constants i) hd' hh.cutoff h₀ (hl i) ht' hI' hj hJ h₁ hx hx' he k
    rw [Fintype.card_fin] at hm
    refine le_add_of_le_of_nonneg (le_trans ?_ hm)
      (mul_nonneg (chargePeak_nonneg _ _ _ _ _ D.sigma D.base) (exp_pos _).le)
    exact mul_le_mul_of_nonneg_left ((D.tilt_weight G hI false i).mono
      fun _ h ↦ ⟨h.2,h.1.2⟩) (by positivity)
  · have hm := V.charged_short (G.plans i) hh.bounded (D.data i).rates hd
      (D.constants i) hd' hh.cutoff h₀ (hl i) ht' hI' hj hJ h₁ hx he k
    rw [Fintype.card_fin] at hm
    refine le_add_of_nonneg_of_le
      (mul_nonneg (tiltPeak_nonneg _ _ _ _ _ D.sigma D.base) (exp_pos _).le)
      (le_trans ?_ hm)
    exact mul_le_mul_of_nonneg_left ((D.tilt_weight G hI true i).mono
      fun _ h ↦ ⟨h.2,h.1.2,h.1.1⟩) (by positivity)

end Blocks

end
end
end PolynomialVisits
