module

public import PolynomialVisits.CurveSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limits of the contributions from drift along a curve and a change of curve -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q T : ℕ} {x : Fin q → ℝ} {i j : Fin q} {u v : ℝ}
variable {κ : Type*} {A : Finset ℝ} {a : ℝ} {p r s : ℝ → κ → ℝ}

def along (A : Finset ℝ) (p : ℝ → κ → ℝ) (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :=
  (√(logGap T (x i):ℝ))⁻¹ • (curve A p (whenAt x i T) - curve A p (beforeAt x i T))

def cross (A : Finset ℝ) (p r : ℝ → κ → ℝ) (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :=
  (√(logGap T (x i):ℝ))⁻¹ • (curve A p (beforeAt x i T) - curve A r (beforeAt x i T))

theorem along_limit (hA : Powers A) (p : ℝ → κ → ℝ) (hx : x ∈ interior q)
    (hd : Function.Injective x) (i : Fin q) :
    Tendsto (along A p x i) atTop (𝓝 (if IsRecord x i then p (1/2) else 0)) := by
  have he (a : ℝ) (ha : a ∈ A) := (power_variation (hA.range _ ha).1 (hA.range _ ha).2 hx hd i).smul
    (tendsto_const_nhds (x := p a))
  have hh := tendsto_finsetSum A he
  have hh' : (∑ a ∈ A, (if a = 1/2 ∧ IsRecord x i then 1 else (0:ℝ)) • p a) =
      (if IsRecord x i then p (1/2) else 0) := by
    rw [sum_eq_single_of_mem (1/2) hA.half]
    · split_ifs with h h' h' <;> simp_all only [one_smul,zero_smul,true_and,not_true_eq_false]
    · intro a _ h
      rw [ite_eq_right (fun he ↦ h he.1),zero_smul]
  rw [hh'] at hh
  exact hh.congr fun T ↦ (curve_change ..).symm

theorem cross_small (hA : Powers A) (p r : ℝ → κ → ℝ) (hx : x ∈ interior q)
    (hd : Function.Injective x) (h : IsRecord x i ∨ 2*separation A p r*summit x i < x i) :
    Tendsto (cross A p r x i) atTop (𝓝 0) := by
  have he (a : ℝ) (ha : a ∈ A) :
      Tendsto (fun T ↦ ((beforeAt x i T:ℝ)^a / √(logGap T (x i):ℝ)) • (p a - r a))
        atTop (𝓝 0) := by
    by_cases hn : p a = r a
    · simp [hn]
    have hh : Tendsto (fun T ↦ (beforeAt x i T:ℝ)^a / √(logGap T (x i):ℝ)) atTop (𝓝 0) := by
      by_cases hr : IsRecord x i
      · exact prior_power_small (hA.range _ ha).1 (hA.range _ ha).2 hx hd hr
      · exact easy_switch hx hd hr ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (separation_ge ha hn) (by norm_num))
          (summit_inside hx i).1.le).trans_lt (h.resolve_left hr))
    simpa only [zero_smul] using hh.smul (tendsto_const_nhds (x := p a - r a))
  have hh := tendsto_finsetSum A he
  rw [sum_const_zero] at hh
  exact hh.congr fun T ↦ (curve_switch ..).symm

def relative (A : Finset ℝ) (p r : ℝ → κ → ℝ) (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :=
  √(logGap T (x i):ℝ) / (beforeAt x i T:ℝ) ^ separation A p r

theorem cross_large (p r : ℝ → κ → ℝ) (hx : x ∈ interior q) (hd : Function.Injective x)
    (hr : ¬IsRecord x i) (hs : x i < 2*separation A p r*summit x i) :
    Tendsto (fun T ↦ relative A p r x i T • cross A p r x i T) atTop
      (𝓝 (p (separation A p r) - r (separation A p r))) := by
  have hm := (separation_cases A p r).resolve_left (by
    intro hz; rw [hz,mul_zero,zero_mul] at hs; exact (mem_interior.mp hx i).1.not_gt hs)
  have he (a : ℝ) (ha : a ∈ A) :
      Tendsto (fun T ↦ ((beforeAt x i T:ℝ)^a / (beforeAt x i T:ℝ) ^ separation A p r) •
        (p a - r a)) atTop (𝓝 (if a = separation A p r then p a - r a else 0)) := by
    by_cases he : a = separation A p r
    · rw [ite_eq_left he]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(before_large hx hd hr).eventually (eventually_gt_atTop 0)] with T ht
      rw [he,div_self (by positivity),one_smul]
    rw [ite_eq_right he]
    by_cases hn : p a = r a
    · simp [hn]
    have hl := (separation_ge ha hn).lt_of_ne he
    have hh := (before_power hx hd hr a).small (before_power hx hd hr (separation A p r))
      (mul_lt_mul_of_pos_right hl (summit_inside hx i).1)
    simpa only [zero_smul] using hh.smul (tendsto_const_nhds (x := p a - r a))
  have hh := tendsto_finsetSum A he
  rw [sum_ite_eq',ite_eq_left hm.1] at hh
  refine hh.congr' ?_
  filter_upwards [(logGap_tendsto (mem_interior.mp hx i).1).eventually (eventually_gt_atTop 0)]
    with T ht
  rw [relative,cross,smul_smul,div_mul_eq_mul_div,mul_inv_cancel₀ (by positivity),one_div,curve_switch]

end Occupation

end
end
end PolynomialVisits
