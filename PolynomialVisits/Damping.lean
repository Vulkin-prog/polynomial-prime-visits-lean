module

public import PolynomialVisits.Characteristic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integrable quadratic majorant on rescaling the lattice cube -/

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

def rateLoss (d : ℕ) (D : ℝ) := exp (d * (2*D))

theorem rateLoss_one (d : ℕ) (hd : 0 ≤ D) : 1 ≤ rateLoss d D :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem Lifts.poisson_real (hl : Lifts φ l) (hr : LinearRange b t u B D)
    (hy : ‖y‖ ≤ π) (k : κ → ℤ) :
    (poissonLog φ t k y).re ≤ Fintype.card ι * (2*D) - decayRate l * u * ‖y‖^2 := by
  have hp := hr.start
  have hd := hr.pos
  have hu : 0 ≤ u := by linarith
  have hh (i : ι) : (t i:ℝ) * (cos (angle φ y i) - 1) ≤ 2*D - u * (1-cos (angle φ y i)) := by
    have hc : u-D ≤ (t i:ℝ) := by
      linarith [(abs_le.mp (hr.close i)).1,mul_le_mul_of_nonneg_right (hr.slope i) hu]
    have h₁ := cos_le_one (angle φ y i)
    have h₂ := neg_one_le_cos (angle φ y i)
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left h₂ hd]
  rw [poissonLog_real]
  refine (sum_le_sum (s := univ) (fun i _ ↦ hh i)).trans ?_
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (hl.torus hy) hu]

theorem Lifts.gaussian_real (hl : Lifts φ l) (hb : ∀ i, 1 ≤ b i)
    (hu : 0 ≤ u) (k : κ → ℤ) (y : κ → ℝ) :
    (normalLog φ b u k y).re ≤ -(decayRate l * u * ‖y‖^2) := by
  have he := sum_le_sum (s := univ) fun i _ ↦
    le_mul_of_one_le_left (sq_nonneg (angle φ y i)) (hb i)
  rw [normalLog_real]
  linarith only [mul_le_mul_of_nonneg_left (hl.euclidean y) hu,
    mul_le_mul_of_nonneg_left he hu]

omit [DecidableEq κ] in
theorem scaled_radius {c : ℝ} (hu : 0 < u) (x : κ → ℝ) :
    c * u * ‖(√u)⁻¹ • x‖^2 = c * ‖x‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,inv_pow,sq_sqrt hu.le]
  field_simp

theorem Lifts.normal_decay (hl : Lifts φ l) (hb : ∀ i, 1 ≤ b i)
    (hu : 0 < u) (k : κ → ℤ) (x : κ → ℝ) :
    ‖Complex.exp (normalLog φ b u k ((√u)⁻¹ • x))‖ ≤ exp (-(decayRate l * ‖x‖^2)) := by
  rw [Complex.norm_exp,exp_le_exp,← scaled_radius hu]
  exact hl.gaussian_real hb hu.le k _

theorem Lifts.poisson_decay (hl : Lifts φ l) (hr : LinearRange b t u B D)
    (hx : ‖(√u)⁻¹ • x‖ ≤ π) (k : κ → ℤ) :
    ‖Complex.exp (poissonLog φ t k ((√u)⁻¹ • x))‖ ≤ rateLoss (Fintype.card ι) D *
      exp (-(decayRate l * ‖x‖^2)) := by
  rw [Complex.norm_exp, rateLoss,← exp_add,exp_le_exp,← scaled_radius
    (zero_lt_one.trans_le hr.start),← sub_eq_add_neg]
  exact hl.poisson_real hr hx k

end
end
end PolynomialVisits
