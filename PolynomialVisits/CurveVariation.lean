module

public import PolynomialVisits.RecordScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variation of powers along a single curve between consecutive times -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q T : ℕ} {x : Fin q → ℝ} {i j : Fin q} {u v : ℝ}

def variation (a : ℝ) (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :=
  ((whenAt x i T:ℝ)^a - (beforeAt x i T:ℝ)^a) / √(logGap T (x i):ℝ)

variable {a : ℝ}

theorem variation_nonneg (ha : 0 ≤ a) (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :
    0 ≤ variation a x i T :=
  div_nonneg (sub_nonneg.mpr (rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (by rw [when_eq]; omega)) ha)) (sqrt_nonneg _)

theorem low_variation (ha : 0 ≤ a) (hb : a < 1/2) (hx : x ∈ interior q) (i : Fin q) :
    Tendsto (variation a x i) atTop (𝓝 0) := by
  have hh : Tendsto (fun T ↦ (logGap T (x i):ℝ)^(-(1/2-a))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp
      (tendsto_natCast_atTop_atTop.comp (logGap_tendsto (mem_interior.mp hx i).1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (variation_nonneg ha x i)) ?_
  filter_upwards [(logGap_tendsto (mem_interior.mp hx i).1).eventually (eventually_gt_atTop 0)]
    with T ht
  rw [neg_sub,rpow_sub (by positivity),variation,sqrt_eq_rpow,when_eq,Nat.cast_add]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr
    (rpow_add_le_add_rpow (by positivity) (by positivity) ha (by linarith))) (by positivity)

theorem record_variation (hx : x ∈ interior q) (hd : Function.Injective x) (hr : IsRecord x i) :
    Tendsto (variation (1/2) x i) atTop (𝓝 1) := by
  have he := record_small hx hd hr
  have hh := (he.add_const 1).sqrt.sub he.sqrt
  rw [zero_add,sqrt_one,sqrt_zero,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(logGap_tendsto (mem_interior.mp hx i).1).eventually (eventually_gt_atTop 0)]
    with T ht
  rw [variation,← sqrt_eq_rpow,← sqrt_eq_rpow,when_eq,Nat.cast_add,sub_div,
    ← sqrt_div (by positivity),← sqrt_div (by positivity),add_div,div_self (by positivity)]

theorem short_variation (hx : x ∈ interior q) (hd : Function.Injective x)
    (hr : ¬ IsRecord x i) : Tendsto (variation (1/2) x i) atTop (𝓝 0) := by
  have he := (short_small hx hd hr).sqrt
  rw [sqrt_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (variation_nonneg (by norm_num) x i)) ?_
  filter_upwards [(logGap_tendsto (mem_interior.mp hx i).1).eventually (eventually_gt_atTop 0),
    (before_large hx hd hr).eventually (eventually_gt_atTop 0)] with T ht hb
  rw [variation,← sqrt_eq_rpow,← sqrt_eq_rpow,when_eq,Nat.cast_add,sqrt_div (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity),mul_self_sqrt (by positivity)]
  have he' := sqrt_le_sqrt (le_add_of_nonneg_right (a := (beforeAt x i T:ℝ))
    (Nat.cast_nonneg (α := ℝ) (logGap T (x i))))
  have he'' := mul_le_mul_of_nonneg_left he' (sqrt_nonneg ((beforeAt x i T:ℝ) + (logGap T (x i):ℝ)))
  nlinarith [sq_sqrt hb.le,sq_sqrt (add_nonneg hb.le
    (Nat.cast_nonneg (α := ℝ) (logGap T (x i))))]

theorem power_variation (ha : 0 < a) (hb : a ≤ 1/2) (hx : x ∈ interior q)
    (hd : Function.Injective x) (i : Fin q) : Tendsto (variation a x i) atTop
      (𝓝 (if a = 1/2 ∧ IsRecord x i then 1 else 0)) := by
  rcases hb.eq_or_lt with rfl | hl
  · by_cases hr : IsRecord x i
    · simpa [hr] using record_variation hx hd hr
    · simpa [hr] using short_variation hx hd hr
  · rw [ite_eq_right (fun h ↦ hl.ne h.1)]
    exact low_variation ha.le hl hx i

theorem prior_power_small (ha : 0 < a) (hb : a ≤ 1/2) (hx : x ∈ interior q)
    (hd : Function.Injective x) (hr : IsRecord x i) :
    Tendsto (fun T ↦ (beforeAt x i T:ℝ)^a / √(logGap T (x i):ℝ)) atTop (𝓝 0) := by
  have he := (record_small hx hd hr).sqrt
  rw [sqrt_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun T ↦ by positivity) fun T ↦ ?_
  rw [sqrt_div (by positivity),sqrt_eq_rpow (beforeAt x i T:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hp : beforeAt x i T = 0
  · simp [hp,Real.zero_rpow ha.ne']
  · exact rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp) hb

end Occupation

end
end
end PolynomialVisits
