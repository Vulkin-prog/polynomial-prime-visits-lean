module

public import PolynomialVisits.IdealPrimeSets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mertens estimate for integral prime ideals from ideal counting -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
  {p q n : ℕ} {I J : Ideal (𝓞 K)}

theorem three_log {y : ℝ} (hy : 3/2 ≤ y) : 1 ≤ 3 * log y := by
  have hp : (0:ℝ) < 3/2 := by norm_num
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  norm_num at h
  linarith [log_le_log hp hy]

theorem through_mertens (K : Type*) [Field K] [NumberField K] :
    ∃ B : ℝ, ∀ y : ℝ, 3/2 ≤ y →
      |W absNorm (through K ⌊y⌋₊) - log (log y)| ≤ B := by
  obtain ⟨c,C,hc,hC,h⟩ := idealBall_linear K
  let d := Module.finrank ℤ (𝓞 K)
  let k := 4*d+1
  let C' := C * (3+4*k:ℝ)
  have hc' : 0 < C' := by unfold C'; positivity
  refine ⟨|log c| + |log (2*C')| + 2*d, fun y hy ↦ ?_⟩
  let n := ⌊y⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr (by linarith)
  have hy₀ : 0 < y := by linarith
  have h₀ : 0 < log y := log_pos (by linarith)
  have h₁ : (n:ℝ) ≤ y := Nat.floor_le hy₀.le
  have h₂ : y < ↑(n+1) := by simpa [n] using Nat.lt_floor_add_one y
  have hm : 1 < (n+1)^k := one_lt_pow₀ (by omega) (by unfold k; omega)
  have hB := Ball.compare (idealBall_ball K) hc.le hC.le h
  have hlow : c * log y ≤ W absNorm (idealBall K n) :=
    (mul_le_mul_of_nonneg_left (log_le_log hy₀ h₂.le) hc.le).trans (hB n).1
  have hu : log ↑(n+1) ≤ 4 * log y := by
    have hu₁ : ↑(n+1) ≤ 2*y := by push_cast; linarith
    have hu₂ := log_le_log (show (0:ℝ) < ↑(n+1) by positivity) hu₁
    rw [log_mul (by norm_num) hy₀.ne'] at hu₂
    linarith [three_log hy,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hhigh : W absNorm (idealBall K ((n+1)^k)) ≤ C' * log y := by
    refine le_trans (hB _).2 ?_
    unfold C'
    rw [mul_assoc, Nat.cast_pow,log_pow]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith [three_log hy,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) k)]
  have hl : 2 * L absNorm (through K n) ≤ log ↑((n+1)^k) := by
    rw [Nat.cast_pow,log_pow]
    have hl₁ : log n ≤ log ↑(n+1) := log_le_log (by positivity) (by push_cast;linarith)
    have hl₂ : (k:ℝ) = 4 * d + 1 := by unfold k; push_cast; rfl
    rw [hl₂]
    have ht : L absNorm (through K n) ≤ (d:ℝ) * (2 * log n) := through_log K hn
    linarith [mul_le_mul_of_nonneg_left hl₁ (Nat.cast_nonneg (α := ℝ) d),
      log_natCast_nonneg (n+1)]
  refine ((distinct_through K n).log_estimate h₀ hc hc' (idealBall_ball K n)
    (fun _ hi ↦ through_covers hi) hlow (idealBall_ball K _) hm hl hhigh).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (through_square K n) zero_le_two) _

end
end
end PolynomialVisits.IdealSums
