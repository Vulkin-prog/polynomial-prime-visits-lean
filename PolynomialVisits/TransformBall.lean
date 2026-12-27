module

public import PolynomialVisits.CumulantBound
public import PolynomialVisits.BlockJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform ball around the origin and a quadratic upper bound for the cumulant -/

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

def columnBudget (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) := 1 + ∑ i, columnSize φ i

theorem columnBudget_pos (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) : 0 < columnBudget φ :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ ↦ columnSize_nn ..)

def innerRadius (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (σ B : ℝ) :=
  min (log 2 / (2 * amplification (Σ i, J i) σ B * columnBudget φ))
    ((1/4) / (((Fintype.card (Σ i, J i):ℝ)+1) * columnBudget φ))

theorem innerRadius_pos (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (σ B : ℝ) :
    0 < innerRadius φ σ B := by
  have := columnBudget_pos φ
  have := zero_lt_one.trans_le (one_amplification (Σ i, J i) σ B)
  exact lt_min (div_pos (log_pos (by norm_num)) (by positivity)) (by positivity)

theorem small_domain (hσ : 0 < σ) (hB : 1 ≤ B) (hy : ‖y‖ ≤ innerRadius φ σ B) :
    Domain σ B 2 m (angle φ y) := by
  have ha := zero_lt_one.trans_le (one_amplification (Σ i, J i) σ B)
  have hc := columnBudget_pos φ
  apply domain_of_amplified hσ hB
  have he := (le_div_iff₀ (by positivity)).mp (hy.trans (min_le_left ..))
  have hu := (lambda_bounds (joinBlocks m) (angle φ y)).2.trans (angle_radius φ y)
  have hu' := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
    (show (∑ i, columnSize φ i) ≤ columnBudget φ from le_add_of_nonneg_left zero_le_one)
    (norm_nonneg y))) ha.le
  norm_num only [Nat.cast_ofNat]
  linarith only [he,hu',log_pos (by norm_num : (1:ℝ) < 2)]

def expense (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) :=
  ∑ i, noise (J i) (c.roots i) (c.rates i)

def curve (P : ∀ i, J i → ℤ[X]) (c : Constants I) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) :=
  ∑ i, quadratic (P i) (c.rates i) (columnBudget φ)

include D in
theorem Prepared.quadratic_bound (ht : 1 ≤ t) (ht' : t ≤ M)
    (hI : Inside L t (joinBlocks m) (angle φ y) R δ)
    (hy : ‖y‖ ≤ innerRadius φ σ B) :
    fullK P s L M B t m (angle φ y) - t * (realImage φ (slopes P) ⬝ᵥ y) ≤
      expense J c + curve P c φ * t * ‖y‖^2 := by
  have hc := columnBudget_pos φ
  have he : realImage φ (slopes P) ⬝ᵥ y =
      ∑ i, multiplicity (P i) ⬝ᵥ sectionAt (angle φ y) i := by
    rw [angle_dot,Fintype.sum_sigma]
    rfl
  rw [he,mul_sum,fullK,←sum_sub_distrib,expense,curve,sum_mul,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hL := zero_lt_one.trans_le D.length
  have hz := (D.samples i).cutoff.trans (cutAt_anti (one_lt_exp_iff.mpr hL) ht')
  refine (D.data i).sample.scale.roots.cumulant_bound (U := columnBudget φ) (y := ‖y‖) (D.data i).rates
    (part_inside hI i) hL ht ht' hz ?_ ?_ (s i)
  · intro j
    refine (angle_le φ y ⟨i,j⟩).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [columnBudget]
    exact le_add_of_nonneg_of_le zero_le_one (single_le_sum (f := columnSize φ)
      (fun p _ ↦ columnSize_nn φ p) (mem_univ (Sigma.mk i j)))
  have hh := (le_div_iff₀ (by positivity)).mp (hy.trans (min_le_right ..))
  rw [mul_comm] at hh
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add (card_row J i) le_rfl) hc.le) (norm_nonneg _)

end Blocks

end
end
end PolynomialVisits
