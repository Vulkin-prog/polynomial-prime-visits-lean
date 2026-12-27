module

public import PolynomialVisits.RoughFees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Super-exponential cancellation over the initial divisors -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open Relative
variable {η C A δ : ℝ} {d p K : ℕ} {g : ℕ → ℝ}
open ArithmeticFunction

def discard (η : ℝ) (j : ℕ) := exp (-(η/4000 * j * exp j))

theorem discard_pos (η : ℝ) (j : ℕ) : 0 < discard η j := exp_pos _

theorem absorb_fees (hη : 0 < η) (hc : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop,
    36 * loss (η/2000) (exp j) * exp (C * (8*(1+j)+4)) ≤ discard η j := by
  have ht := (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
    (by positivity : 0 < η/4000)
  filter_upwards [ht.eventually (eventually_ge_atTop (log 36+20*C)),eventually_ge_atTop 1]
    with j hj hj'
  change log 36+20*C ≤ η/4000 * exp (j:ℝ) at hj
  have hh : (1:ℝ) ≤ j := Nat.one_le_cast.mpr hj'
  have hg : (j:ℝ) ≤ log (2+exp j) := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith
  rw [loss,discard,←exp_log (by norm_num : (0:ℝ) < 36),←exp_add,←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ η/2000*exp j),
    mul_le_mul_of_nonneg_left hh (log_nonneg (by norm_num : (1:ℝ) ≤ 36)),
    mul_le_mul_of_nonneg_left hh hc]

def moderate (A : ℝ) (a : ℕ → ℂ) := ∀ d : ℕ, ‖a d‖ ≤ A ^ cardFactors d

def initialSum (x η : ℝ) (j : ℕ) (a : ℕ → ℂ) (m : ℕ) :=
  ∑ d ∈ initial x η j, if d ∣ m then a d else 0

theorem initial_formula (P : ℤ[X]) (x η : ℝ) (j : ℕ) (g : ℕ → ℝ) (a : ℕ → ℂ) :
    complexMean (dyad x) (fun n ↦ (signed P x j g n:ℂ) * initialSum x η j a (sizeValue P n)) =
      ∑ d ∈ initial x η j, a d * (portion P x j d g:ℂ) := by
  unfold complexMean initialSum portion average
  simp only [mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun d _ ↦ ?_
  push_cast
  rw [←mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hd : d ∣ sizeValue P n <;> simp [hd,flag,mul_comm]

theorem initial_bound (hP : Regular P) (hη : 0 < η) (ha : 0 < A) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ x : ℝ in atTop, ∀ a, moderate A a → ∀ g, SignedTest g →
      ‖complexMean (dyad x) (fun n ↦
        (signed P x j g n:ℂ) * initialSum x η j a (sizeValue P n))‖ ≤ discard η j := by
  obtain ⟨C,hC,h⟩ := portion_bound hP hη
  have he := eulerCost_nonneg hC (by norm_num : (1:ℝ)/2 < 1) (log A) 0
  filter_upwards [h,absorb_fees hη he] with j hj hb
  filter_upwards [hj,initial_fees hη ha hC j,eventually_gt_atTop (0:ℝ)] with x hx hf hx'
  intro a hw g hg
  rw [initial_formula]
  have hl : 0 ≤ 36 * loss (η/2000) (exp j) := by unfold loss;positivity
  refine (norm_sum_le ..).trans (le_trans ?_ ((mul_le_mul_of_nonneg_left hf hl).trans hb))
  rw [mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  obtain ⟨hd,hb,hr⟩ := (mem_initial hx').mp hd
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (hw d) (hx d hd.ne' hr hb g hg) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

end Signs

end
end
end PolynomialVisits
