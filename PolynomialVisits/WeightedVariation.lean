module

public import PolynomialVisits.VariationTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Equation (weightedtv) and arbitrary projections of the vector -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E P K A H₀ : ℝ} {J S : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}
  {m : ℕ → ι → ℝ≥0} {g : (ι → ℤ) → ℂ}

def variationPrice (d h : ℕ) (δ B C D E R : ℝ) :=
  4 * R + 4*(weightedBound d h δ B C D 0 0 + 8*h + ratePrice d C E δ * squareSeries)

omit [DecidableEq ι] in
theorem UnitTest.deviation_bound (hF : UnitTest μ F) (hx : Measurable (Z j)) (m : ℕ → ι → ℝ≥0) :
    Variation (deviation μ Z m F j) 2 :=
  ((hF.variation hx).sub ((qC_total (m j)).scale (∫ ω, F ω ∂μ))).mono
    (by linarith [hF.mean])

variable (H : Joint μ r N U Z L M h J δ B C D)
include H

/-- The good times require no bound on the largest atom of the actual
vector. The other times cost at most four times their harmonic mass. -/
theorem Joint.weighted_tv {R : ℝ} (hF : UnitTest μ F) (hJ : J ⊆ S)
    (hx : ∀ j ∈ S, Measurable (Z j)) (he : ∑ j ∈ S \ J, 1/(j:ℝ) ≤ R)
    (hd : ∀ j ∈ J, ∀ i, |(r i j:ℝ) - m j i| ≤ E) :
    ∑ j ∈ S, variationNorm (deviation μ Z m F j)^2 / j ≤
      variationPrice (Fintype.card ι) h δ B C D E R := by
  rw [← sum_sdiff hJ,variationPrice]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hb := (hF.deviation_bound (hx j (Finset.mem_sdiff.mp hj).1) m).bound
    rw [mul_one_div,show (4:ℝ) = 2^2 by norm_num]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hb _)
      (Nat.cast_nonneg _)
  refine (sum_le_sum (s := J) fun j hj ↦ H.variation_step hF hj (hd j hj)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have hp := H.radius
  have he' : 0 ≤ ratePrice (Fintype.card ι) C E δ := by
    unfold ratePrice meanPrice shiftPrice
    positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add (add_le_add (H.residual_variation hF) ?_)
    (mul_le_mul_of_nonneg_left (squareSeries_bound J) he')
  refine (sum_le_sum_of_subset_of_nonneg H.times
    (fun j _ _ ↦ chaosRow_nonneg μ r N F j)).trans ?_
  exact (H.model.chaos H.rates hF.sq).trans
    (mul_le_of_le_one_right (by positivity) hF.variance_bound)

theorem Joint.projected_tv {R : ℝ} {Y : Type*} (hF : UnitTest μ F) (hJ : J ⊆ S)
    (hx : ∀ j ∈ S, Measurable (Z j)) (he : ∑ j ∈ S \ J, 1/(j:ℝ) ≤ R)
    (hd : ∀ j ∈ J, ∀ i, |(r i j:ℝ) - m j i| ≤ E) (φ : ℕ → (ι → ℤ) → Y) :
    ∑ j ∈ S, variationNorm (pushMass (φ j) (deviation μ Z m F j))^2 / j ≤
      variationPrice (Fintype.card ι) h δ B C D E R := by
  refine le_trans (sum_le_sum fun j hj ↦ ?_) (H.weighted_tv hF hJ hx he hd)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _)
    (pushMass_l1 (φ j) (hF.deviation_bound (hx j hj) m).summable) _) (Nat.cast_nonneg _)

end
end
end PolynomialVisits
