module

public import PolynomialVisits.RecordLaplace
public import PolynomialVisits.OneCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar resolvent and its logarithmic primitive -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {ι : Type*} {c v : ι → ℝ} {a s t z u w : ℝ}

def resolvent1 (z w u : ℝ) := (1-z*w*u)⁻¹
def fraction (z a w u : ℝ) := z * (a * w * resolvent1 z w u)
def primitive (z a w u : ℝ) := -a * log (1-z*w*u)

theorem denom_le (hz : z ≤ 0) (hw : 0 ≤ w) (hu : 0 ≤ u) : 1 ≤ 1 - z*w*u :=
  by linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hz hw) hu]

theorem scalar_resolves (hz : z ≤ 0) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    resolvent1 z w u = 1 + z*(u*w*resolvent1 z w u) := by
  have he := zero_lt_one.trans_le (denom_le hz hw hu)
  rw [resolvent1]
  field_simp
  ring

theorem scalar_bound (hz : z ≤ 0) (hw : 0 ≤ w) (hu : 0 ≤ u) : ‖resolvent1 z w u‖ ≤ 1 := by
  have he := denom_le hz hw hu
  rw [resolvent1,Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans he))]
  exact inv_le_one_of_one_le₀ he

theorem fraction_interval (hz : z ≤ 0) (hw : 0 ≤ w) (hs : 0 ≤ s) (ht : s ≤ t) (a : ℝ) :
    IntervalIntegrable (fraction z a w) volume s t := by
  refine ContinuousOn.intervalIntegrable (a := s) (b := t) ?_
  rw [Set.uIcc_of_le ht]
  exact continuousOn_const.mul (continuousOn_const.mul
    ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.inv₀
      (fun _ hu ↦ (zero_lt_one.trans_le (denom_le hz hw (hs.trans hu.1))).ne')))

theorem primitive_integral (hz : z ≤ 0) (hw : 0 ≤ w) (hs : 0 ≤ s) (ht : s ≤ t) (a : ℝ) :
    (∫ u in Set.Ioc s t, fraction z a w u) = primitive z a w t - primitive z a w s := by
  rw [← intervalIntegral.integral_of_le ht]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (fraction_interval hz hw hs ht a)
  intro x hx
  rw [Set.uIcc_of_le ht] at hx
  have h₀ := zero_lt_one.trans_le (denom_le hz hw (hs.trans hx.1))
  have he : HasDerivAt (fun y ↦ 1-z*w*y) (-(z*w)) x := by
    simpa using ((hasDerivAt_id' x).const_mul (z*w)).const_sub 1
  convert (he.log h₀.ne').const_mul (-a) using 1
  all_goals first | rfl | (rw [fraction,resolvent1,div_eq_mul_inv]; ring)

theorem primitive_full (hz : z ≤ 0) (hw : 0 ≤ w) (a : ℝ) :
    (∫ u in Set.Ioo 0 1, fraction z a w u) = -a * log (1-z*w) := by
  rw [← integral_Ioc_eq_integral_Ioo,primitive_integral hz hw le_rfl zero_le_one]
  simp [primitive]

theorem primitive_analytic (hw : 0 ≤ w) (ht : 0 ≤ t) (a : ℝ) :
    AnalyticOnNhd ℝ (fun z ↦ primitive z a w t) (Set.Iio 0) := by
  intro z hz
  have he : AnalyticAt ℝ (fun z ↦ 1-z*w*t) z :=
    analyticAt_const.fun_sub ((analyticAt_id.fun_mul analyticAt_const).fun_mul analyticAt_const)
  exact analyticAt_const.fun_mul (he.log (zero_lt_one.trans_le
    (denom_le (show z < 0 from hz).le hw ht)))

end Occupation

end
end
end PolynomialVisits
