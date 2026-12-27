module

public import PolynomialVisits.FourierMethod
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gamma variables and the unit-rate exponential as moment limits -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {μ : Measure ℝ} {q n : ℕ} {u t v B : ℝ}

open ProbabilityTheory
variable {a : ℝ}

def gammaLaw (a : ℝ) (ha : 0 < a) : ProbabilityMeasure ℝ :=
  ⟨gammaMeasure a 1,isProbabilityMeasure_gammaMeasure ha one_pos⟩

def expLaw : ProbabilityMeasure ℝ :=
  ⟨expMeasure 1,isProbabilityMeasure_expMeasure one_pos⟩

def shapeMoment (a : ℝ) (q : ℕ) := Gamma (a+q) / Gamma a

theorem gamma_meas (a : ℝ) : Measurable (gammaPDF a 1) :=
  (measurable_gammaPDFReal a 1).ennreal_ofReal

theorem gamma_finite (a : ℝ) : ∀ᵐ x ∂volume, gammaPDF a 1 x < ⊤ :=
  Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

theorem gamma_nonneg (a : ℝ) : Positive (gammaMeasure a 1) := by
  rw [Positive,gammaMeasure,ae_withDensity_iff (gamma_meas a)]
  exact Eventually.of_forall fun x h ↦ le_of_not_gt (fun hn ↦ h (gammaPDF_of_neg hn))

theorem gamma_shift (ha : 0 < a) (q : ℕ) :
    (fun x ↦ (gammaPDF a 1 x).toReal • x^q) =ᵐ[volume]
      (fun x ↦ shapeMoment a q * (gammaPDF (a+q) 1 x).toReal) := by
  have hh : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hh] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · simp [gammaPDF_of_neg h]
  have hg := Gamma_pos_of_pos ha
  have hg' := Gamma_pos_of_pos (show (0:ℝ) < a + q by positivity)
  have he : x ^ (a+q-1) = x ^ (a-1) * x^q := by
    rw [show a+q-1 = a-1+q by ring,Real.rpow_add h,rpow_natCast]
  rw [smul_eq_mul,gammaPDF_of_nonneg h.le,gammaPDF_of_nonneg h.le,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    he,shapeMoment,one_rpow,one_rpow]
  field_simp

theorem gamma_powers (ha : 0 < a) : FinitePowers (gammaMeasure a 1) := by
  intro q
  rw [gammaMeasure,integrable_withDensity_iff_integrable_smul' (gamma_meas a)
    (gamma_finite _)]
  have he := lintegral_gammaPDF_eq_one (show 0 < a+q by positivity) one_pos
  exact ((integrable_toReal_of_lintegral_ne_top (gamma_meas _).aemeasurable
    (he.trans_ne ENNReal.one_ne_top)).const_mul (shapeMoment a q)).congr (gamma_shift ha q).symm

theorem gamma_moment (ha : 0 < a) (q : ℕ) :
    power (gammaMeasure a 1) q = shapeMoment a q := by
  rw [power,gammaMeasure,integral_withDensity_eq_integral_toReal_smul (gamma_meas _)
    (gamma_finite _),integral_congr_ae (gamma_shift ha q),integral_const_mul,
    integral_toReal (gamma_meas _).aemeasurable (gamma_finite _),
    lintegral_gammaPDF_eq_one (by positivity) one_pos,ENNReal.toReal_one,mul_one]

@[simp] theorem exp_moment (q : ℕ) : power expLaw q = q.factorial := by
  rw [show expLaw.toMeasure = gammaMeasure 1 1 from rfl,
    gamma_moment one_pos,shapeMoment,add_comm,Gamma_nat_eq_factorial,Gamma_one,div_one]

theorem shape_step (ha : 0 < a) (q : ℕ) :
    shapeMoment a (q+1) = (a+q) * shapeMoment a q := by
  rw [shapeMoment,shapeMoment,Nat.cast_succ,← add_assoc,
    Gamma_add_one (by positivity),mul_div_assoc]

theorem shape_bound (ha : 0 < a) (hb : a ≤ 1) (q : ℕ) : shapeMoment a q ≤ q.factorial := by
  induction q with
  | zero => simp [shapeMoment,(Gamma_pos_of_pos ha).ne']
  | succ q ih =>
    rw [shape_step ha,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Occupation

end
end
end PolynomialVisits
