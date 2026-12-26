module

public import PolynomialVisits.SignInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform arithmetic hypotheses for every fixed nonconstant polynomial -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

theorem eventual_value (hP : P ≠ 0) : ∀ᶠ x : ℝ in atTop,
    ∀ n ∈ dyad x, P.eval (n:ℤ) ≠ 0 := by
  obtain ⟨a,ha⟩ := (finite_setOfPred_isRoot hP).bddAbove
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (a:ℝ)] with x hx hx'
  intro n hn h
  have he : (n:ℤ) ≤ a := ha (show (n:ℤ) ∈ {y | P.IsRoot y} from h)
  exact (not_lt.mpr hx') (((mem_dyad hx).mp hn).1.trans_le (by exact_mod_cast he))

theorem dyad_small (hx : 4 ≤ x) (h : (n:ℝ) ≤ 2*x) :
    (n:ℝ) ≤ exp (2*log x) := by
  rw [two_mul,exp_add,exp_log (by linarith : 0 < x)]
  nlinarith

theorem dyad_bound (P : ℤ[X]) : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℝ in atTop,
    ∀ n ∈ dyad x, (sizeValue P n:ℝ) ≤ exp (log x * B) := by
  obtain ⟨D,_,hD⟩ := Controlled.eval (by norm_num : (0:ℝ) ≤ 2) () P
  refine ⟨max D 1,le_max_right ..,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with x hx hl
  intro n hn
  have he : ShiftBound (fun _ : Unit ↦ (n:ℤ)) 2 (log x) := by
    intro i
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact dyad_small hx ((mem_dyad (by linarith)).mp hn).2
  have hh := hD hl he
  rw [sizeValue,←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  refine hh.trans (exp_le_exp.mpr ?_)
  rw [mul_comm (log x)]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith)

theorem eventual_setting (hP : P ≠ 0) : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℝ in atTop,
    Setting (singlePoly P) (shiftsAt x) 0 (dyad x).card 2 (1/2) B (log x) (lastTime x) ∧
    conditioned (singlePoly P) (shiftsAt x) (dyad x).card (frozen (log x) (lastTime x)) 0 =
      range (dyad x).card ∧
    (∀ n ∈ dyad x, (sizeValue P n:ℝ) ≤ exp (log x * B)) ∧ ∀ n ∈ dyad x, P.eval (n:ℤ) ≠ 0 := by
  obtain ⟨B,hB,hb⟩ := dyad_bound P
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),hb,eventual_value hP] with x hx hv hn
  have hx' : 1 < x := by linarith
  have hg (n : ℕ) (h : n ∈ range (dyad x).card) : Good (singlePoly P) (shiftsAt x) n := by
    intro i
    rw [eval_origin]
    exact hn _ (in_interval h)
  have hc : conditioned (singlePoly P) (shiftsAt x) (dyad x).card
      (frozen (log x) (lastTime x)) 0 = range (dyad x).card := by
    simp [last_empty hx',conditioned,sample,filter_true_of_mem hg]
  refine ⟨⟨?_,?_,interval_size hx,?_,(last_cut hx').ge,?_,?_⟩,hc,hv,hn⟩
  · intro i
    have hs : (⌊x⌋₊:ℝ) + 1 ≤ 2*x := by linarith [Nat.floor_le (by linarith : 0 ≤ x)]
    simpa [shiftsAt,abs_of_nonneg (by positivity : 0 ≤ (⌊x⌋₊:ℝ)+1)] using
      dyad_small (n := ⌊x⌋₊+1) hx (by push_cast; exact hs)
  · exact fun _ _ h ↦ False.elim (h (Subsingleton.elim ..))
  · rw [hc]
    intro n h
    refine ⟨hg n h,fun i ↦ ?_⟩
    rw [eval_origin]
    exact hv _ (in_interval h)
  · rw [last_empty hx']
    simp only [cost,prod_empty,Nat.cast_one]
    exact one_le_exp_iff.mpr (by have := log_pos hx'; positivity)
  · simp [last_empty hx']

theorem eventually_time (T : ℝ) :
    ∀ᶠ x : ℝ in atTop, T ≤ lastTime x ∧ (⌊log (log x)⌋₊:ℝ) ≤ lastTime x := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually
    (eventually_ge_atTop (max T 0))] with x h
  exact ⟨(le_max_left ..).trans (h.trans (ell_le x)),
    (Nat.floor_le ((le_max_right ..).trans h)).trans (ell_le x)⟩

end
end
end PolynomialVisits.Signs
