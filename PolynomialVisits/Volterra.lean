module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A scalar Volterra equation with an integrable coefficient -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory
open scoped Topology

theorem ac_exp {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    AbsolutelyContinuousOnInterval (fun t ↦ exp (f t)) 0 1 := by
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨K,hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-C) C) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval
    (fun t ht ↦ abs_le.mp (by simpa using hC t ht)) hf

/-- An absolutely continuous integrating factor handles measurable tests,
including arbitrary prescribed values at the jump points. -/
theorem exponential_solution {F f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo 0 1))
    (hF : IntegrableOn (fun u ↦ F u * f u) (Set.Ioo 0 1))
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, F t = 1 + ∫ u in Set.Ioo 0 t, F u * f u) :
    F 1 = exp (∫ u in Set.Ioo 0 1, f u) := by
  have ha := (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) (f := f) (zero_le_one : (0:ℝ) ≤ 1)).mpr hf
  have hb := (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) (f := fun u ↦ F u * f u) (zero_le_one : (0:ℝ) ≤ 1)).mpr hF
  let P (t : ℝ) := 1 + ∫ u in (0:ℝ)..t, F u * f u
  let Q (t : ℝ) := -(∫ u in (0:ℝ)..t, f u)
  have hP : AbsolutelyContinuousOnInterval P 0 1 :=
    ((LipschitzWith.const (α := ℝ) (1:ℝ)).lipschitzOnWith
      (s := Set.uIcc (0:ℝ) 1)).absolutelyContinuousOnInterval.add
      (hb.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc)
  have hQ : AbsolutelyContinuousOnInterval Q 0 1 :=
    (ha.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).neg
  have hp (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) : P t = F t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    unfold P
    rw [intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo,← he t ht]
  have hw : AbsolutelyContinuousOnInterval (fun t ↦ P t * exp (Q t)) 0 1 :=
    hP.mul (ac_exp hQ)
  have hu : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIcc (0:ℝ) 1 →
      HasDerivAt (fun x ↦ P x * exp (Q x)) 0 t := by
    filter_upwards [ha.ae_hasDerivAt_integral,hb.ae_hasDerivAt_integral] with t ht ht' hm
    have hu' : HasDerivAt P (F t * f t) t := (ht' hm _ Set.left_mem_uIcc).const_add 1
    have hv : HasDerivAt Q (-f t) t := (ht hm _ Set.left_mem_uIcc).neg
    convert hu'.mul hv.exp using 1
    rw [hp t hm]
    ring
  obtain ⟨r,hr⟩ := hw.const_of_ae_hasDerivAt_zero hu
  have h := (hr 1 Set.right_mem_uIcc).trans (hr 0 Set.left_mem_uIcc).symm
  rw [hp 1 Set.right_mem_uIcc] at h
  have h₀ : P 0 * exp (Q 0) = 1 := by simp [P,Q]
  rw [h₀] at h
  unfold Q at h
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    exp_neg,← div_eq_mul_inv,div_eq_one_iff_eq (exp_pos _).ne'] at h
  exact h

end Occupation

end
end
end PolynomialVisits
