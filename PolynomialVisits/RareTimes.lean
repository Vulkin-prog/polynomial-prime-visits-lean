module

public import PolynomialVisits.LateTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All power moments for the number of failed matches -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory Valuations
open scoped Topology
variable {d j T q : ℕ} {S : Finset ℕ} {L M R c : ℝ}

def decay (c : ℝ) := min (c * log 2) 1

theorem decay_positive (hc : 0 < c) : 0 < decay c :=
  lt_min (mul_pos hc (log_pos (by norm_num))) one_pos

theorem failure_bound (hc : 0 < c) (hz : 3/2 ≤ cutAt (exp L) M)
    (hj : 1 ≤ (j:ℝ)) (ht : (j:ℝ) ≤ M) :
    normalLoss c j + 1/L ≤ 4 * exp (-decay c * j) := by
  have hp := cut_lower hz
  have hn := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have he : normalLoss c j ≤ exp (-decay c * j) := by
    rw [normalLoss,exp_le_exp,neg_mul,neg_le_neg_iff]
    calc
      _ ≤ c * log 2 * j := mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)
      _ = c * j * log 2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) hc.le)
        (Real.log_le_log (by norm_num) (by linarith)) hn.le (by positivity)
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hp
  have hy : 1/L ≤ 3 * exp (-M) := by
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ hL (exp_pos _)]
    linarith
  have hw : decay c * j ≤ M := (mul_le_of_le_one_left (Nat.cast_nonneg j)
    (show decay c ≤ 1 from min_le_right ..)).trans ht
  have hv : exp (-M) ≤ exp (-decay c * j) := by rw [exp_le_exp,neg_mul]; linarith
  linarith

def badPrice (c R : ℝ) (q : ℕ) :=
  1 + (4 * |R|) * ∑' j : ℕ, (j:ℝ)^q * exp (-decay c * j)

def beforeEnd (L : ℝ) (T : ℕ) := Icc 1 T \ terminal L T

theorem failure_sum (hc : 0 < c) (hz : 3/2 ≤ cutAt (exp L) M) (ht : (T:ℝ) ≤ M)
    {p : ℕ → ℝ} (hb : ∀ j ∈ beforeEnd L T, p j ≤ R * (normalLoss c j + 1/L)) (q : ℕ) :
    1 + ∑ j ∈ beforeEnd L T, (j:ℝ)^q * p j ≤ badPrice c R q := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul q (decay_positive hc)
  have he := hs.sum_le_tsum (beforeEnd L T) (fun _ _ ↦ by positivity)
  refine add_le_add_right (le_trans ?_ (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 4*|R|))) 1
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_sdiff.mp hj).1
  have hh := failure_bound hc hz (show 1 ≤ (j:ℝ) by exact_mod_cast hl)
    ((Nat.cast_le.mpr hu).trans ht)
  have hL := lt_of_lt_of_le (by positivity) (cut_lower hz)
  have hp := (hb j hj).trans (mul_le_mul (le_abs_self R) hh
    (add_nonneg (normalLoss_pos ..).le (by positivity)) (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left hp (pow_nonneg (Nat.cast_nonneg j) q)).trans_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω}

def failures {Ω : Type*} (S : Finset ℕ) (E : ℕ → Set Ω) (z : Ω) : ℝ :=
  ((S.filter (fun j ↦ z ∈ E j)).card:ℝ)

theorem failures_nonneg {S' : Type*} (S : Finset ℕ) (E : ℕ → Set S') (z : S') :
    0 ≤ failures S E z := Nat.cast_nonneg _

omit [MeasurableSpace Ω] in
theorem failures_le (hs : S ⊆ Icc 1 T) (E : ℕ → Set Ω) (q : ℕ) (z : Ω) :
    failures S E z ^ q ≤ 1 + ∑ j ∈ S, (j:ℝ)^q * (E j).indicator (1 : Ω → ℝ) z := by
  let W := S.filter (fun j ↦ z ∈ E j)
  have he : ∑ j ∈ S, (j:ℝ)^q * (E j).indicator (1 : Ω → ℝ) z = ∑ j ∈ W, (j:ℝ)^q := by
    simp [W,Set.indicator,sum_filter]
  rw [he]
  change ((W.card:ℝ)^q) ≤ _
  by_cases hn : W.Nonempty
  · have hh : W ⊆ Icc 1 (W.max' hn) := fun j hj ↦
      mem_Icc.mpr ⟨(mem_Icc.mp (hs (mem_filter.mp hj).1)).1,le_max' W j hj⟩
    have hc : W.card ≤ W.max' hn := by simpa [Nat.card_Icc] using card_le_card hh
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hc) q).trans
      ((single_le_sum (f := fun j : ℕ ↦ (j:ℝ)^q) (fun _ _ ↦ by positivity)
        (max'_mem W hn)).trans (le_add_of_nonneg_left zero_le_one))
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,sum_empty,add_zero]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem failures_integrable (h : ∀ j ∈ S, MeasurableSet (E j)) (q : ℕ) :
    Integrable (fun z ↦ failures S E z ^ q) μ := by
  have hm : Measurable (failures S E) := by
    have he : failures S E = fun z ↦ ∑ j ∈ S, (E j).indicator (1 : Ω → ℝ) z := by
      funext z
      simp [Set.indicator,sum_boole,failures]
    rw [he]
    exact Finset.measurable_fun_sum _ fun j hj ↦ measurable_const.indicator (h j hj)
  refine Integrable.of_bound (hm.pow_const q).aestronglyMeasurable ((S.card:ℝ)^q)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (failures_nonneg ..) _)]
  exact pow_le_pow_left₀ (failures_nonneg ..) (Nat.cast_le.mpr (card_filter_le _ _)) q

theorem bad_moment (hc : 0 < c) (hz : 3/2 ≤ cutAt (exp L) M) (ht : (T:ℝ) ≤ M)
    (h : ∀ j ∈ beforeEnd L T, MeasurableSet (E j))
    (hb : ∀ j ∈ beforeEnd L T, μ.real (E j) ≤ R * (normalLoss c j + 1/L)) (q : ℕ) :
    (∫ z, failures (beforeEnd L T) E z ^ q ∂μ) ≤ badPrice c R q := by
  let f (j : ℕ) (z : Ω) := (j:ℝ)^q * (E j).indicator (1 : Ω → ℝ) z
  have hi (j) (hj : j ∈ beforeEnd L T) : Integrable (f j) μ :=
    ((integrable_const (1:ℝ)).indicator (h j hj)).const_mul _
  refine (integral_mono (failures_integrable h q)
    ((integrable_const 1).add (integrable_finsetSum _ hi))
    (failures_le sdiff_subset E q)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ hi]
  refine le_trans (le_of_eq ?_) (failure_sum hc hz ht hb q)
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  dsimp only [f]
  rw [integral_const_mul,integral_indicator_one (h j hj)]

end Occupation

end
end
end PolynomialVisits
