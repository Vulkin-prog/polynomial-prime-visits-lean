module

public import PolynomialVisits.TransferredCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Entropy at one threshold after the mean correction -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t u : ι → ℝ≥0}
  {D L R H : ℝ} {j : ℕ} {f g : (ι → ℤ) → ℂ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U X : Ω → ι → ℤ} {m : ι → ℝ≥0}

def mixedPrice (d : ℕ) (D H A B L : ℝ) (j : ℕ) :=
  entropyPrice (transferredPrice d D H A j) B L

/-- Single-time form. Here `t` is the process parameter, `u` its additive
correction by the expected shift, and `m` the actual count mean. -/
theorem entropy_transfer (ht : ∀ i, 0 < (t i:ℝ)) (hh : 0 < H) (hj : 0 < j)
    (hd : ∀ i, |(u i:ℝ) - t i| ≤ D) (hc : ∀ i, (t i:ℝ) ≤ 2 * u i)
    (hu : ∀ i, H*j ≤ (u i:ℝ)) (he : displacementRate t u = avgShift μ U)
    (hr : 0 ≤ R) (hs : ∀ i, 4*R ≤ (t i:ℝ)) (hf : ∀ x ∉ box t R, f x = 0)
    (hg : Summable g)
    (hX : Measurable X) (hm : Matched (lawGrid μ X) m)
    (hL : LogMoment (lawGrid μ X) (poissonWeight u) L)
    (hfg : ∀ x, weightedLaw μ (fun _ ↦ 1) X x - qC t x
      - correction t (meanShift μ (fun _ ↦ 1) U) x = f x + g x) :
    FiniteKL (lawGrid μ X) (poissonWeight m) ∧
    TV (lawGrid μ X) (poissonWeight m) ^ 2 ≤ KL (lawGrid μ X) (poissonWeight m) ∧
    KL (lawGrid μ X) (poissonWeight m) ≤
      mixedPrice (Fintype.card ι) D H (errorSq (box t R) (qMass t) f) (∑' x, ‖g x‖) L j := by
  have hp (i : ι) : 0 < (u i:ℝ) := lt_of_lt_of_le (by positivity) (hu i)
  have hc' := hm.toMassOne.entropy (poisson_matched u).toMassOne (poissonWeight_pos hp)
    (fun x ↦ (f (asInt x)).re - tangentError t u x) (fun x ↦ (g (asInt x)).re)
    (fun x ↦ law_correction ht hX he x (hfg _)) (transferred_cost ht hh hj hd hc hu hr hs hf)
    (real_variation hg) hL
  exact ⟨(hm.project hp hc'.1).summable, hm.tv hp hc'.1, (hm.minimal hp hc'.1).trans hc'.2⟩

def budgetKL (d : ℕ) (D H A E L : ℝ) :=
  8 * (comparisonFactor d D * A + inversePrice d D H * squareSeries) +
    2 * E^2 + √2 * E * √L

theorem sum_of_sqrt_budget {J : Finset ℕ} {a : ℕ → ℝ} {E : ℝ} (ha : ∀ i ∈ J, 0 ≤ a i)
    (hu : ∑ j ∈ J, √(a j) ≤ E) : ∑ j ∈ J, a j ≤ E^2 := by
  have he : ∑ j ∈ J, a j = ∑ j ∈ J, √(a j)^2 :=
    sum_congr rfl fun j hj ↦ (sq_sqrt (ha j hj)).symm
  rw [he]
  refine (sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ sqrt_nonneg _).trans ?_
  exact pow_le_pow_left₀ (by positivity) hu _

theorem mixed_total {J : Finset ℕ} {a b : ℕ → ℝ} {A E : ℝ} (d : ℕ) (D H L : ℝ)
    (ha : ∑ j ∈ J, a j ≤ A) (hb : ∀ j ∈ J, 0 ≤ b j) (he : ∑ j ∈ J, √(b j) ≤ E) :
    ∑ j ∈ J, mixedPrice d D H (a j) (b j) L j ≤ budgetKL d D H A E L := by
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ comparisonFactor d D by
    unfold comparisonFactor; positivity)
  have h2 := mul_le_mul_of_nonneg_left (squareSeries_bound J) (show 0 ≤ inversePrice d D H by
    unfold inversePrice; positivity)
  have h3 := sum_of_sqrt_budget hb he
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (sqrt_nonneg (2:ℝ))) (sqrt_nonneg L)
  simp only [mixedPrice,entropyPrice,transferredPrice,budgetKL,sum_add_distrib,← sum_mul,← mul_sum]
  linarith

end
end
end PolynomialVisits
