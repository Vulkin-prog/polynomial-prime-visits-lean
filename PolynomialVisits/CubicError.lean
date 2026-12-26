module

public import PolynomialVisits.Damping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounded perturbations and the cubic remainder in the characteristic exponent -/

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

def columnSize (φ : (ι → ℤ) →+ (κ → ℤ)) (i : ι) :=
  ∑ a, |(φ (stepAt i) a:ℝ)|

def anglePrice (φ : (ι → ℤ) →+ (κ → ℤ)) (B : ℝ) :=
  ∑ i, |B| * columnSize φ i ^ 3 * exp (columnSize φ i * π)

def linearPrice (φ : (ι → ℤ) →+ (κ → ℤ)) (D : ℝ) :=
  ∑ i, D * columnSize φ i

omit [Fintype ι] [DecidableEq κ] in
theorem columnSize_nn (φ : (ι → ℤ) →+ (κ → ℤ)) (i : ι) : 0 ≤ columnSize φ i :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

omit [Fintype ι] [DecidableEq κ] in
theorem angle_le (φ : (ι → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (i : ι) :
    |angle φ y i| ≤ columnSize φ i * ‖y‖ := by
  rw [angle,dotProduct,columnSize,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y a)
    (abs_nonneg _)

theorem log_term (a β v : ℝ) (hu : 0 ≤ u) (hβ : 0 ≤ β) (hb : β ≤ B) (hd : |a - β*u| ≤ D) :
    ‖(a:ℂ)*(wave v-1) - ((β*u:ℝ):ℂ) * (I*v - (v:ℂ)^2/2)‖ ≤
      D * |v| + |B| * u * (|v|^3 * exp |v|) := by
  have he : (a:ℂ)*(wave v-1) - ((β*u:ℝ):ℂ) * (I*v - (v:ℂ)^2/2) =
      ((a-β*u:ℝ):ℂ)*(wave v-1) + ((β*u:ℝ):ℂ)*(wave v-1-(I*v-(v:ℂ)^2/2)) := by
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hβ hu)]
  exact add_le_add (mul_le_mul hd (chord_le _) (norm_nonneg _) ((abs_nonneg _).trans hd))
    (mul_le_mul (mul_le_mul_of_nonneg_right (hb.trans (le_abs_self _)) hu)
      (wave_cubic v) (norm_nonneg _) (by positivity))

omit [DecidableEq κ] in
theorem log_comparison (φ : (ι → ℤ) →+ (κ → ℤ)) (hr : LinearRange b t u B D)
    (hy : ‖y‖ ≤ π) (k : κ → ℤ) :
    ‖poissonLog φ t k y - normalLog φ b u k y‖ ≤
    linearPrice φ D * ‖y‖ + anglePrice φ B * (u * ‖y‖^3) := by
  have hu := zero_le_one.trans hr.start
  have hd := hr.pos
  rw [poissonLog,normalLog,sub_sub_sub_cancel_right,← sum_sub_distrib,
    linearPrice,anglePrice,sum_mul,sum_mul,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have ha := angle_le φ y i
  have hc := columnSize_nn φ i
  refine (log_term _ _ _ hu (zero_le_one.trans (hr.slope i)) (hr.bound i) (hr.close i)).trans ?_
  have he := exp_le_exp.mpr (ha.trans (mul_le_mul_of_nonneg_left hy hc))
  refine add_le_add ((mul_le_mul_of_nonneg_left ha hd).trans_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 3) he (exp_pos _).le
      (by positivity)) (by positivity : 0 ≤ |B| * u)).trans_eq ?_
  ring

omit [DecidableEq κ] in
theorem log_comparison_scaled (φ : (ι → ℤ) →+ (κ → ℤ)) (hr : LinearRange b t u B D)
    (hx : ‖(√u)⁻¹ • x‖ ≤ π) (k : κ → ℤ) :
    ‖poissonLog φ t k ((√u)⁻¹ • x) - normalLog φ b u k ((√u)⁻¹ • x)‖ ≤
      (linearPrice φ D * ‖x‖ + anglePrice φ B * ‖x‖^3) / √u := by
  have hu := zero_lt_one.trans_le hr.start
  refine (log_comparison φ hr hx k).trans_eq ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have he : u * ((√u)⁻¹ * ‖x‖)^3 = ‖x‖^3 / √u := by
    field_simp
    rw [sq_sqrt hu.le]
  rw [he]
  ring

end
end
end PolynomialVisits
