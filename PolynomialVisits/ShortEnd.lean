module

public import PolynomialVisits.PrimeErrors
public import PolynomialVisits.LocalError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control of the times outside the good range -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {C A L M α : ℝ} {S T : Finset ℕ} {d r n a j : ℕ}

theorem short_end (hL : 0 < L) (hl : 1 ≤ log L) (hz : 3/2 ≤ cutAt (exp L) M)
    (hj : 1 ≤ (j:ℝ)) (hα : α ≤ 1) (h : cutAt (exp L) (j+α) ≤ L^2) :
    M ≤ (j:ℝ) + 10 * √(j:ℝ) := by
  have hp := zero_lt_one.trans_le hl
  have h₁ := log_le_log (by unfold cutAt; positivity) h
  rw [log_cut,log_pow,Nat.cast_ofNat,div_le_iff₀ (exp_pos _)] at h₁
  have h₂ := log_le_log hL h₁
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by norm_num) hp.ne',log_exp] at h₂
  have h₃ : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₄ : log L ≤ 6*j := by linarith [half_log hp]
  have h₅ : √(log L) ≤ 3*√(j:ℝ) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have h₆ : log (log L) ≤ 2*√(log L) :=
    by linarith [log_sqrt hp.le,log_le_sub_one_of_pos (sqrt_pos_of_pos hp)]
  have h₇ := log_le_log (by positivity : 0 < 1/3*exp M) (cut_lower hz)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,one_div,log_inv] at h₇
  have h₈ : log (3:ℝ) ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith [one_le_sqrt.mpr hj]

theorem short_sum (h : ∀ j ∈ T, 1 ≤ (j:ℝ) ∧ (j:ℝ) ≤ M ∧ M ≤ (j:ℝ)+10*√(j:ℝ)) :
    ∑ j ∈ T, 1/√(j:ℝ) ≤ 11 := by
  by_cases ht : T.Nonempty
  · let m := T.min' ht
    obtain ⟨hm,hm',hm''⟩ := h m (min'_mem _ _)
    have hu : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr hm
    have hs : T ⊆ Icc m ⌊M⌋₊ := fun j hj ↦
      mem_Icc.mpr ⟨min'_le _ _ hj,Nat.le_floor (h j hj).2.1⟩
    have hn := Nat.le_floor hm'
    have hc : (T.card:ℝ) ≤ 11*√(m:ℝ) := by
      have hw : (T.card:ℝ) ≤ (↑(Icc m ⌊M⌋₊).card:ℝ) := Nat.cast_le.mpr (card_le_card hs)
      rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hw
      linarith [Nat.floor_le (show 0 ≤ M by linarith)]
    refine (sum_le_sum (g := fun _ ↦ 1/√(m:ℝ)) fun j hj ↦
      one_div_le_one_div_of_le (by linarith) (sqrt_le_sqrt (Nat.cast_le.mpr (min'_le _ _ hj)))).trans ?_
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by linarith)).mpr hc
  rw [not_nonempty_iff_eq_empty.mp ht,sum_empty]
  norm_num

/-- The good part of a translated grid, after dropping its bounded initial segment. -/
def core (S : Finset ℕ) (a d : ℕ) (A L α : ℝ) :=
  S.filter (fun j ↦ a ≤ j ∧ relevant d A L (j+α))

theorem core_subset : core S a d A L α ⊆ S := filter_subset ..

theorem core_range (ht : S ⊆ Icc 1 n) : core S a d A L α ⊆ Icc a n := by
  intro j hj
  obtain ⟨hj',ha,_⟩ := mem_filter.mp hj
  exact mem_Icc.mpr ⟨ha,(mem_Icc.mp (ht hj')).2⟩

theorem bad_sum (hL : 0 < L) (hl : 1 ≤ log L) (hz : 3/2 ≤ cutAt (exp L) M)
    (ht : S ⊆ Icc 1 n) (hn : (n:ℝ)+α ≤ M) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∑ j ∈ S \ core S a d A L α, 1/√(j:ℝ) ≤ (a:ℝ) + 11 := by
  let T := S \ core S a d A L α
  have hw (j : ℕ) (hj : j ∈ T) := mem_Icc.mp (ht (mem_sdiff.mp hj).1)
  rw [←sum_filter_add_sum_filter_not T (fun j ↦ j < a)]
  refine add_le_add ?_ (short_sum (M := M) ?_)
  · have hs : T.filter (fun j ↦ j < a) ⊆ range a := fun j hj ↦
      mem_range.mpr (mem_filter.mp hj).2
    refine le_trans (sum_le_sum (g := fun _ ↦ (1:ℝ)) fun j hj ↦ ?_) ?_
    · have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast (hw j (mem_filter.mp hj).1).1
      exact one_div_le_one_div_of_le zero_lt_one (one_le_sqrt.mpr h₁) |>.trans_eq (one_div_one)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ((card_le_card hs).trans_eq (card_range _))
  intro j h
  obtain ⟨hj,ha⟩ := mem_filter.mp h
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (hw j hj).1
  have hn' : (j:ℝ) ≤ n := Nat.cast_le.mpr (hw j hj).2
  refine ⟨hj',by linarith,short_end hL hl hz hj' hα' (le_of_not_ge ?_)⟩
  intro h₁
  exact (mem_sdiff.mp hj).2 (mem_filter.mpr
    ⟨(mem_sdiff.mp hj).1,le_of_not_gt ha,Or.inl h₁⟩)

theorem bad_scales (hL : 0 < L) (hl : 1 ≤ log L) (hz : 3/2 ≤ cutAt (exp L) M)
    (ht : S ⊆ Icc 1 n) (hn : (n:ℝ)+α ≤ M) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hr : 0 < r) :
    ∑ j ∈ S \ core S a d A L α, 1/atomScale r j ≤ (a:ℝ) + 11 := by
  refine le_trans (sum_le_sum fun j hj ↦ ?_) (bad_sum hL hl hz ht hn hα hα')
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (mem_Icc.mp (ht (mem_sdiff.mp hj).1)).1
  have hw := one_le_sqrt.mpr hj'
  exact one_div_le_one_div_of_le (zero_lt_one.trans_le hw) (le_self_pow₀ hw hr.ne')

end
end
end PolynomialVisits.Valuations
