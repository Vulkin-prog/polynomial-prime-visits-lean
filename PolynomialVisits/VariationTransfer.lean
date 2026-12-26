module

public import PolynomialVisits.MeanVariation
public import PolynomialVisits.ZeroScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for the full weighted vector at each well-coupled time -/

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

def ratePrice (d : ℕ) (C E δ : ℝ) :=
  (d:ℝ)^2 * C^2 / (4*δ) + meanPrice d E (4*δ)

theorem variation_arithmetic {s y a b x e t : ℝ}
    (ht : 1 ≤ t) (he : 0 ≤ e)
    (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hs : 0 ≤ s)
    (h : s ≤ x + √(t*y) + a * √(1/(b*t)) + √(e/t)) :
    s^2 / t ≤ 4 * (x^2 + y + (a^2/b + e) * (1/t^2)) := by
  have hp : 0 < t := by linarith
  have h4 (u v w z : ℝ) : (u+v+w+z)^2 ≤ 4*(u^2+v^2+w^2+z^2) := by
    nlinarith [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (u-z),
      sq_nonneg (v-w),sq_nonneg (v-z),sq_nonneg (w-z)]
  refine (div_le_div_of_nonneg_right ((pow_le_pow_left₀ hs h 2).trans (h4 _ _ _ _)) hp.le).trans ?_
  rw [sq_sqrt (mul_nonneg hp.le hy),mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have heq : 4 * (x^2 + t*y + a^2*(1/(b*t)) + e/t) / t =
      4 * (x^2/t + y + (a^2/b + e) * (1/t^2)) := by
    simp only [div_eq_mul_inv,mul_inv,← mul_assoc]
    field_simp
    ring
  rw [heq]
  gcongr
  exact div_le_self (sq_nonneg _) ht

theorem Joint.variation_step (H : Joint μ r N U Z L M h J δ B C D)
    (hF : UnitTest μ F) (hj : j ∈ J) (hd : ∀ i, |(r i j:ℝ) - m j i| ≤ E) :
    variationNorm (deviation μ Z m F j)^2 / j ≤ 4 *
    (variationNorm (shiftResidual μ r N Z F U j)^2 + chaosRow μ r N F j +
      ratePrice (Fintype.card ι) C E δ * (1/(j:ℝ)^2)) := by
  have hp : 0 < j := H.rates.start.trans (mem_Icc.mp (H.times hj)).1
  have hδ := H.radius
  have hC := H.nonneg
  have hr (i : ι) : 4*δ*j ≤ (r i j:ℝ) := by
    rw [mul_assoc]
    exact H.small j (H.times hj) i
  have hc := correction_variation hp (by positivity) hC hr (H.moment.coord H.measU hF)
  have he := ((poisson_variation_bound hp (by positivity) hr hd).scale (∫ ω, F ω ∂μ)).mono
    (mul_le_of_le_one_left (sqrt_nonneg _) hF.mean)
  have hs := variation_self (H.shift_summable hF hj)
  have hy := H.model.centered_variation H.rates (H.times hj) hF.sq
  have hb := (((hs.add hy).add hc).add he).bound
  simp only [H.model.centered_cell (H.times hj) hF,shiftResidual,atomR,Pi.sub_apply] at hb
  have hstep : variationNorm (deviation μ Z m F j) ≤ variationNorm (shiftResidual μ r N Z F U j) +
      √(j * chaosRow μ r N F j) + Fintype.card ι * C * √(1/(4*δ*j)) +
      √(meanPrice (Fintype.card ι) E (4*δ)/j) := by
    rw [mul_assoc (Fintype.card ι:ℝ) C]
    refine le_trans (le_of_eq ?_) hb
    refine tsum_congr fun x ↦ congrArg norm ?_
    unfold deviation
    ring
  unfold ratePrice
  rw [← mul_pow]
  exact variation_arithmetic (by exact_mod_cast hp)
    (by unfold meanPrice shiftPrice; positivity)
    (by positivity) (chaosRow_nonneg μ r N F j) (tsum_nonneg fun _ ↦ norm_nonneg _) hstep

end
end
end PolynomialVisits
