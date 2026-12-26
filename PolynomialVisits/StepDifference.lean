module

public import PolynomialVisits.Observations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The long increment averaged over the initial observation -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M j l h : ℕ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] {φ : (ι → ℤ) →+ (κ → ℤ)}
  {b : ι → ℝ} {D B E K : ℝ} {S : Finset ℕ}

theorem difference_mean {f g : Ω → ℝ} {a c x y : ℝ} (hf : HasMean μ f a)
    (hg : Integrable g μ) (hc : 0 ≤ c)
    (he : ∀ ω, c * |x - f ω| ≤ K * (y + g ω)) :
    c * |x - a| ≤ K * (y + ∫ ω, g ω ∂μ) := by
  have hh := ((((HasMean.one (μ := μ)).mul x).sub hf).mul c)
  simp only [mul_one] at hh
  have hd : Integrable (fun ω ↦ K * (y + g ω)) μ := ((integrable_const y).add hg).const_mul K
  rw [← abs_of_nonneg hc, ← abs_mul,← Real.norm_eq_abs,← hh.2]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hh.1.norm hd ?_).trans_eq ?_)
  · intro ω
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc] using he ω
  rw [integral_const_mul,integral_add (integrable_const _) hg]
  simp

theorem radius_sub (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (j : ℕ) (u v : κ → ℤ) :
    ‖u-v‖ ≤ radiusAt φ b j v + radiusAt φ b j u := by
  let m := (j:ℝ) • realImage φ b
  have he : ‖u-v‖ ≤ ‖toRealVec u - toRealVec v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ ?_
    simpa only [Pi.sub_apply,toRealVec,Int.norm_eq_abs,Real.norm_eq_abs,Int.cast_sub]
      using norm_le_pi_norm (toRealVec u - toRealVec v) a
  exact he.trans ((norm_sub_le_norm_sub_add_norm_sub _ m _).trans_eq
    (by rw [norm_sub_rev m,add_comm]; rfl))

variable (H : Observations μ r N L M S b B D)
  (q : PoissonBounds φ B (2*D) K)
  {x y : κ → ℤ}

include H q

theorem Observations.diff_mean (hj : j ∈ S) (hl : l ∈ S) (hlt : j < l) (x y : κ → ℤ) :
    atomScale (Fintype.card κ) (l-j) * √(↑(l-j):ℝ) *
      |hitProb μ (modelAt φ N l - modelAt φ N j) (y-x) - hitProb μ (modelAt φ N l) y| ≤
      K * (radiusAt φ b j x + spreadPrice φ B D * √j) := by
  have hc := hit_conditional (modelAt_measurable φ (H.meas j hj))
    (modelAt_measurable φ (H.meas l hl)) (H.indep hj hl hlt.le φ) y
  obtain ⟨hi,he⟩ := H.model.spread (H.times hj) (H.meas j hj) (H.linear j hj) φ
  have hk := q.positive
  refine le_trans (difference_mean hc hi
    (mul_nonneg (atomScale_nonneg _ _) (sqrt_nonneg _)) ?_)
    (mul_le_mul_of_nonneg_left (add_le_add_right he _) hk.le)
  intro ω
  let z := modelAt φ N j ω
  rw [H.transition hj hl hlt.le φ]
  have hg := q.gradient (H.increment hj hl hlt) (z-x) (y-z)
  rw [show y-z+(z-x) = y-x by abel] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (radius_sub φ b j z x) hk.le)

end
end
end PolynomialVisits
