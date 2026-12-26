module

public import PolynomialVisits.CubicError
public import PolynomialVisits.RadialIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integrable error independent of time, bounded mean perturbation and target -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Matrix
open Complex (I)
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ} {b : ι → ℝ} {x y : κ → ℝ}
  {t : ι → ℝ≥0} {u B D : ℝ} {k : κ → ℤ}

def fourierCost (φ : (ι → ℤ) →+ (κ → ℤ)) (l : κ → ι → ℤ) (B D : ℝ) (x : κ → ℝ) :=
  (‖x‖ + 2 * rateLoss (Fintype.card ι) D *
    (linearPrice φ D * ‖x‖ + anglePrice φ B * ‖x‖^3)) * exp (-(decayRate l * ‖x‖^2))

def fundamentalCube (κ : Type*) [Fintype κ] := {y : κ → ℝ | ‖y‖ ≤ π}

def cutWave (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (k : κ → ℤ) :=
  (fundamentalCube κ).indicator (fun y ↦ Complex.exp (poissonLog φ t k y))

omit [DecidableEq κ] in
theorem fourierCost_integrable (φ : (ι → ℤ) →+ (κ → ℤ)) (l : κ → ι → ℤ) (B D : ℝ) :
    Integrable (fourierCost φ l B D) := by
  let A := 2 * rateLoss (Fintype.card ι) D
  have hc := decayRate_pos l
  have h := (sup_moment κ hc 1).add
    ((((sup_moment κ hc 1).const_mul (linearPrice φ D)).add
      ((sup_moment κ hc 3).const_mul (anglePrice φ B))).const_mul A)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [fourierCost,Pi.add_apply,A]
  ring

omit [DecidableEq κ] in
theorem prices_nonneg (φ : (ι → ℤ) →+ (κ → ℤ)) (B : ℝ) (hd : 0 ≤ D) :
    0 ≤ 2 * rateLoss (Fintype.card ι) D *
      (linearPrice φ D * ‖x‖ + anglePrice φ B * ‖x‖^3) := by
  have h₁ : 0 ≤ linearPrice φ D := sum_nonneg fun i _ ↦ mul_nonneg hd (columnSize_nn φ i)
  have h₂ : 0 ≤ anglePrice φ B := sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (columnSize_nn φ i) _)) (exp_pos _).le
  unfold rateLoss
  positivity

theorem Lifts.fourier_error (hl : Lifts φ l) (hr : LinearRange b t u B D)
    (k : κ → ℤ) (x : κ → ℝ) :
    ‖cutWave φ t k ((√u)⁻¹ • x) - gaussKernel (diffusion φ b) (modelOffset φ b u k) x‖ ≤
      fourierCost φ l B D x / √u := by
  have hu := zero_lt_one.trans_le hr.start
  have hg := hl.normal_decay hr.slope hu k x
  have hp := rateLoss_one (Fintype.card ι) hr.pos
  rw [← normalLog_scale hu,cutWave,fourierCost]
  by_cases hx : ‖(√u)⁻¹ • x‖ ≤ π
  · rw [Set.indicator_of_mem (show (√u)⁻¹ • x ∈ fundamentalCube κ from hx)]
    have hh := exp_difference (hl.poisson_decay hr hx k)
      (hg.trans (le_mul_of_one_le_left (exp_pos _).le hp))
    refine hh.trans ((mul_le_mul_of_nonneg_left (log_comparison_scaled φ hr hx k)
      (by unfold rateLoss; positivity)).trans ?_)
    rw [add_mul _ (2 * _ * _)]
    conv_rhs => rw [add_div]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by positivity))
    ring
  · rw [Set.indicator_of_notMem (show (√u)⁻¹ • x ∉ fundamentalCube κ from hx),zero_sub,norm_neg]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div] at hx
    have he : √u ≤ ‖x‖ := (one_le_div (by positivity : 0 < √u)).mp
      (le_trans (by linarith [one_le_pi_div_two] : 1 ≤ π) (le_of_not_ge hx))
    refine hg.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [mul_comm _ (√u)]
    exact mul_le_mul_of_nonneg_right (he.trans (le_add_of_nonneg_right (prices_nonneg φ B hr.pos)))
      (exp_pos _).le

end
end
end PolynomialVisits
