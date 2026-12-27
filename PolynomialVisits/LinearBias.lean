module

public import PolynomialVisits.TiltedPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positive part criterion for mixed ω and Ω counts -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

def tiltRadius (θ : ι → ℝ) := ∑ i, |θ i|

def lambdaPlus (m : ι → Bool) (θ : ι → ℝ) :=
  ∑ i, if m i then max (θ i) 0 else 0

def logRatio (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ) (p : ℕ) :=
  if cutAt (exp L) t < (p:ℝ) then lambdaPlus m θ else 0

def primeBias (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ) (p : ℕ) (u : ι → ℕ) :=
  if cutAt (exp L) t < (p:ℝ) then exp (toRealVec (score m p u) ⬝ᵥ θ) else 1

theorem lambda_bounds (m : ι → Bool) (θ : ι → ℝ) :
    0 ≤ lambdaPlus m θ ∧ lambdaPlus m θ ≤ tiltRadius θ := by
  constructor
  · exact sum_nonneg fun i _ ↦ by split <;> first | exact le_max_right .. | exact le_rfl
  · refine sum_le_sum fun i _ ↦ ?_
    split
    · exact max_le (le_abs_self _) (abs_nonneg _)
    · exact abs_nonneg _

theorem radius_pos (θ : ι → ℝ) : 0 ≤ tiltRadius θ := sum_nonneg (fun _ _ ↦ abs_nonneg _)

theorem score_bound (m : ι → Bool) (θ : ι → ℝ) (p : ℕ) (u : ι → ℕ) :
    |toRealVec (score m p u) ⬝ᵥ θ| ≤ tiltRadius θ * high u := by
  rw [dotProduct,tiltRadius,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simp only [toRealVec,score,Int.cast_natCast,Nat.abs_cast]
  exact_mod_cast (show count (m i) (u i) ≤ high u from le_trans
    (by rw [count]; split <;> first | exact le_rfl | exact min_le_left ..) (le_high u i))

theorem score_upper (m : ι → Bool) (θ : ι → ℝ) (p : ℕ) (u : ι → ℕ) :
    toRealVec (score m p u) ⬝ᵥ θ ≤ tiltRadius θ + lambdaPlus m θ * high u := by
  rw [dotProduct,lambdaPlus,tiltRadius,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [toRealVec,score,Int.cast_natCast,count]
  split
  · exact le_add_of_nonneg_of_le (abs_nonneg _) (by
      rw [mul_comm]
      exact mul_le_mul (le_max_left ..) (Nat.cast_le.mpr (le_high u i))
        (Nat.cast_nonneg _) (le_max_right ..))
  · rw [zero_mul,add_zero]
    exact (le_abs_self _).trans (by
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by exact_mod_cast min_le_right (u i) 1))

theorem primeBias_bounds (m : ι → Bool) (hR : tiltRadius θ ≤ R) (L t : ℝ) (p : ℕ) :
    Bias R (exp (logRatio L t m θ p)) (primeBias L t m θ p) := by
  have hr := (radius_pos θ).trans hR
  obtain ⟨hl,hu⟩ := lambda_bounds m θ
  have he : score m p 0 = 0 := by funext i; simp [score,count]
  have hz : toRealVec (score m p 0) = 0 := by rw [he]; funext i; simp [toRealVec]
  refine ⟨hr,one_le_exp_iff.mpr ?_,exp_le_exp.mpr ?_,
    by simp [primeBias,hz],fun u ↦ ?_,fun u ↦ ?_⟩
  · unfold logRatio
    split <;> first | exact hl | exact le_rfl
  · unfold logRatio
    split
    · exact hu.trans hR
    · exact hr
  · unfold primeBias
    split
    · rw [exp_le_exp]
      exact (neg_le_neg (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _))).trans
        (abs_le.mp (score_bound m θ p u)).1
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  · rw [←exp_natCast_mul,←exp_add]
    unfold primeBias logRatio
    split
    · rw [exp_le_exp,mul_comm (high u:ℝ)]
      exact (score_upper m θ p u).trans (add_le_add_left hR _)
    · simp [one_le_exp_iff,hr]

end Valuations

end
end
end PolynomialVisits
