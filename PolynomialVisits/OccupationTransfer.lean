module

public import PolynomialVisits.RareTimes
public import PolynomialVisits.RandomLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every occupation moment for paths agreeing outside a thin set -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ι → ℤ}
    {X : (ι → ℤ) → Ω → ℝ} {M C K : ℝ} {T q d : ℕ}
    {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {Y Z : ℕ → Ω → E} {k : ℕ → E} {b : (ι → ℤ) → ℕ → E}
    {L c R : ℝ} {D : ℕ → Set Ω}

theorem power_of_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (q : ℕ) :
    (x+y+z)^q ≤ 3^q * (x^q+y^q+z^q) := by
  let a := max (max x y) z
  have ha : x ≤ a := (le_max_left ..).trans (le_max_left ..)
  have hb : y ≤ a := (le_max_right ..).trans (le_max_left ..)
  have hc : z ≤ a := le_max_right ..
  have he : x+y+z ≤ 3*a := by linarith
  refine (pow_le_pow_left₀ (by positivity) he q).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hp := pow_nonneg hx q
  have hq := pow_nonneg hy q
  have hr := pow_nonneg hz q
  dsimp only [a]
  rcases le_total (max x y) z with h|h
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left h]
  rcases le_total x y with h'|h'
  · rw [max_eq_right h']
    linarith
  rw [max_eq_left h']
  linarith

variable (ha : ∀ j ∈ beforeEnd L T, ∀ z ∉ D j,
    Z j z = k j → Y j z = b (U z) j)

include ha in
omit [Fintype ι] [MeasurableSpace Ω] [AddCommGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] in
theorem split_count (z : Ω) :
    countAt Z k 1 T z ≤ countAt Y (b (U z)) 1 T z + failures (beforeEnd L T) D z +
      ((terminal L T).card:ℝ) := by
  have hh (j : ℕ) (hj : j ∈ beforeEnd L T) :
      point Z k j z ≤ point Y (b (U z)) j z + (if z ∈ D j then 1 else 0) := by
    by_cases hz : z ∈ D j
    · rw [ite_eq_left hz]
      exact (point_le ..).trans (le_add_of_nonneg_left (point_nonneg ..))
    rw [ite_eq_right hz,add_zero]
    by_cases hk : Z j z = k j
    · simp [point,hk,ha j hj z hz hk]
    simp [point,hk]
    split <;> simp
  have hs : terminal L T ⊆ Icc 1 T := filter_subset ..
  have he := sum_sdiff (f := fun j ↦ point Z k j z) hs
  have hu := sum_le_sum hh
  rw [sum_add_distrib,sum_boole] at hu
  simp only [countAt,Pi.one_apply,one_mul]
  rw [← he]
  refine add_le_add (hu.trans (add_le_add_left ?_ _)) ?_
  · exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ point_nonneg ..
  · simpa using sum_le_card_nsmul (terminal L T) (fun j ↦ point Z k j z) 1
      (fun j _ ↦ point_le ..)

include ha in
omit [Fintype ι] [MeasurableSpace Ω] [AddCommGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] in
theorem split_power (hL : 0 < L) (hl : 1 ≤ log L) (hz : 3/2 ≤ cutAt (exp L) M)
    (ht : (T:ℝ) ≤ M) (hp : 0 < T) (hd : d = 1 ∨ d = 2) (q : ℕ) (z : Ω) :
    ratio d Z k T z ^ q ≤ 3^q *
      (ratio d Y (b (U z)) T z ^ q + failures (beforeEnd L T) D z ^ q + 10^q) := by
  refine le_trans (pow_le_pow_left₀ (ratio_nonneg ..) ?_ q)
    (power_of_three (ratio_nonneg ..) (failures_nonneg ..) (by norm_num) _)
  have hh := div_le_div_of_nonneg_right (split_count ha z) (visitMass_nonneg d T)
  rw [add_div,add_div] at hh
  exact hh.trans (add_le_add (add_le_add_right
    (div_le_self (failures_nonneg ..) (visitMass_one d hp)) _)
    (terminal_bound hL hl hz ht hp hd))

def actualCost (r : ℕ) (C K c R : ℝ) (q : ℕ) :=
  3^q * (selectionCost r C K q + badPrice c R q + 10^q)

include ha in
theorem comparison_moment (P : Kernel μ T d Y K)
    (hu : Measurable U) (hU : ShiftMoment μ U C) (hZ : ∀ j ∈ Icc 1 T, Measurable (Z j))
    (hL : 0 < L) (hl : 1 ≤ log L) (hz : 3/2 ≤ cutAt (exp L) M)
    (ht : (T:ℝ) ≤ M) (hp : 0 < T) (hd : d = 1 ∨ d = 2)
    (hc : 0 < c) (hD : ∀ j ∈ beforeEnd L T, MeasurableSet (D j))
    (hb : ∀ j ∈ beforeEnd L T, μ.real (D j) ≤ R * (Valuations.normalLoss c j + 1/L))
    (q : ℕ) :
    (∫ z, ratio d Z k T z ^ q ∂μ) ≤ actualCost (Fintype.card ι) C K c R q := by
  obtain ⟨hi,hi'⟩ := P.dependent_level hp hu hU b q
  have hs := failures_integrable (μ := μ) hD q
  have hs' := bad_moment hc hz ht hD hb q
  refine (integral_mono (ratio_integrable hZ d k q)
    (((hi.add hs).add (integrable_const _)).const_mul _) (split_power ha hL hl hz ht hp hd q)).trans ?_
  simp only [Pi.add_apply]
  have ha' : Integrable (fun z ↦ ratio d Y (b (U z)) T z^q + failures (beforeEnd L T) D z^q) μ := hi.add hs
  rw [integral_const_mul,integral_add ha' (integrable_const _),
    integral_add hi hs,integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add hi' hs') _) (by positivity)

end Occupation

end
end
end PolynomialVisits
