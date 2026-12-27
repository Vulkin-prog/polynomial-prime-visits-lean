module

public import PolynomialVisits.TiltMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit uniform threshold for all scales below the square of the observation time -/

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

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

theorem tilt_room (ht : 32 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t) (hδ : 0 < δ)
    (ht' : 1/δ ≤ t) (u : ℝ) (hu : 1 ≤ u) (hu' : u ≤ t^2) :
    2 * rankin u L ≤ δ := by
  have he := large_time ht
  have h₀ : log (3/2) ≤ L/exp t :=
    (log_le_log (by norm_num) hz).trans_eq (log_cut L t)
  have h₁ := one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/2 by norm_num)
  norm_num at h₁
  have ha := (le_div_iff₀ (exp_pos _)).mp (h₁.trans h₀)
  have hp : 0 < t := by linarith
  have hL : 0 < L := by linarith [exp_pos t]
  have hw : log (2+u) ≤ 4*t := by
    have hu₀ : 0 < 2+u := by linarith
    have hq : √(2+u) ≤ 2*t := le_of_sq_le_sq
      (by rw [sq_sqrt hu₀.le]; nlinarith) (by linarith)
    linarith [log_sqrt hu₀.le,log_le_sub_one_of_pos (sqrt_pos_of_pos hu₀)]
  have hs : u * log (2+u) ≤ 4*t^3 :=
    (mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ u)).trans
      ((mul_le_mul_of_nonneg_right hu' (by linarith : 0 ≤ 4*t)).trans_eq (by ring))
  have hg := (div_le_iff₀ hδ).mp ht'
  unfold rankin
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hl : t^4 ≤ L := by linarith [show 0 ≤ t^4 by positivity]
  linarith only [hs,mul_le_mul_of_nonneg_left hl hδ.le,
    mul_le_mul_of_nonneg_right hg (show 0 ≤ t^3 by positivity)]

theorem in_direction {κ : Type*} [Fintype κ] {k : κ → ℤ} {y : κ → ℝ} {D : ℝ}
    (ht : 0 ≤ t) (hD : 0 ≤ D) (hy : tiltRadius y ≤ R) (h : ∀ i, |(k i:ℝ)| ≤ D*t) :
    toRealVec k ⬝ᵥ y ≤ R*(D*t) := by
  have hd := mul_nonneg hD ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy hd)
  rw [dotProduct,tiltRadius,sum_mul]
  refine sum_le_sum fun i _ ↦ le_trans (le_abs_self _) ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

end Valuations

end
end
end PolynomialVisits
