module

public import PolynomialVisits.HarmonicLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact harmonic identities for the alternating prediction -/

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

variable {m C : ℝ} {r : ℕ → ℝ}

def excess (r : ℕ → ℝ) (m : ℝ) (n : ℕ) :=
  2*partialMean (fun j ↦ max (r j-m) 0) n / lengthH n

def squares (r : ℕ → ℝ) (n : ℕ) :=
  partialMean (fun j ↦ (r j)^2) n / lengthH n

theorem predict_excess (m B : ℝ) (n : ℕ) :
    2*partialMean (fun j ↦ max (predicted m B j-m) 0) n =
      |B| * lengthH n + B * imbalance n := by
  unfold lengthH imbalance partialMean
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hh : |(-1:ℝ)^j*B| = |B| := by rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have he (z : ℝ) : 2*max z 0 = |z| + z := by
    rcases le_total 0 z with h|h
    · rw [max_eq_left h,abs_of_nonneg h];ring
    rw [max_eq_right h,abs_of_nonpos h];ring
  dsimp only [predicted]
  rw [add_sub_cancel_left,←mul_div_assoc,he,hh]
  ring

theorem predict_square (m B : ℝ) (n : ℕ) :
    partialMean (fun j ↦ predicted m B j ^ 2) n =
      (m^2+B^2) * lengthH n + 2*m*B*imbalance n := by
  unfold lengthH imbalance partialMean
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp only [predicted]
  rw [add_sq,mul_pow,←pow_mul,mul_comm j 2,pow_mul]
  norm_num
  ring

theorem pos_distance (u v : ℝ) : |max (u-m) 0 - max (v-m) 0| ≤ |u-v| := by
  rw [abs_le]
  have hh := abs_le.mp (le_refl |u-v|)
  rcases le_total m u with h|h <;> rcases le_total m v with g|g <;>
    simp only [max_def] <;> split_ifs <;> constructor <;> linarith [abs_nonneg (u-v)]

theorem square_distance (u v : ℝ) (h : |v| ≤ 2) :
    |u^2-v^2| ≤ (u-v)^2 + 4*|u-v| := by
  rw [show u^2-v^2 = (u-v)^2 + 2*v*(u-v) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

theorem normalized {u v D : ℝ} (hn : 1 ≤ n)
    (hu : |u-v*lengthH n| ≤ D*√(lengthH n)) :
    |u / lengthH n - v| ≤ D / √(lengthH n) := by
  have hh := zero_lt_one.trans_le (lengthH_one hn)
  rw [show u / lengthH n - v = (u-v*lengthH n)/lengthH n by field_simp,abs_div,abs_of_pos hh,div_le_div_iff₀ hh (by positivity)]
  exact (mul_le_mul_of_nonneg_right hu (sqrt_nonneg _)).trans_eq (by
    rw [mul_assoc,mul_self_sqrt hh.le])

theorem Alternating.excess (h : Alternating r m B C n) (hb : |B| ≤ 1) (hn : 1 ≤ n) :
    |Signs.excess r m n - (|B|)| ≤ (2*√C + 1)/√(lengthH n) := by
  apply normalized hn
  let u := fun j ↦ max (r j-m) 0
  let v := fun j ↦ max (predicted m B j-m) 0
  have he : |partialMean u n - partialMean v n| ≤ √C*√(lengthH n) := by
    refine (mean_dist n u v).trans (le_trans ?_ h.cs)
    unfold partialMean
    exact sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right (pos_distance ..) (Nat.cast_nonneg _)
  have hh : |B*imbalance n| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (imbalance_le n)
  have hu : 2*partialMean u n - |B| * lengthH n =
      2*(partialMean u n - partialMean v n) + B*imbalance n := by
    unfold v;linarith only [predict_excess m B n]
  change |2*partialMean u n - |B| * lengthH n| ≤ _
  rw [hu]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [one_le_sqrt.mpr (lengthH_one hn)]

theorem Alternating.squares (h : Alternating r m B C n) (hm : |m| ≤ 1) (hb : |B| ≤ 1)
    (hc : 0 ≤ C) (hn : 1 ≤ n) :
    |Signs.squares r n - (m^2+B^2)| ≤ (C+4*√C+2)/√(lengthH n) := by
  apply normalized hn
  let u := fun j ↦ r j^2
  let v := fun j ↦ predicted m B j^2
  have he : |partialMean u n - partialMean v n| ≤ C + 4*(√C*√(lengthH n)) := by
    refine (mean_dist n u v).trans (le_trans ?_
      (add_le_add h (mul_le_mul_of_nonneg_left h.cs (by norm_num : (0:ℝ) ≤ 4))))
    unfold partialMean
    rw [mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (square_distance _ _ (predict_le hm hb j)) (Nat.cast_nonneg _)
  have hh : |2*m*B*imbalance n| ≤ 2 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) (imbalance_le n)).trans
      ((mul_le_of_le_one_right (by positivity) hb).trans (mul_le_of_le_one_right (by norm_num) hm))
  have hu : partialMean u n - (m^2+B^2)*lengthH n =
      (partialMean u n - partialMean v n) + 2*m*B*imbalance n := by
    unfold v;linarith only [predict_square m B n]
  change |partialMean u n - (m^2+B^2)*lengthH n| ≤ _
  rw [hu]
  refine (abs_add_le ..).trans ?_
  have h₀ := one_le_sqrt.mpr (lengthH_one hn)
  linarith [mul_le_mul_of_nonneg_left h₀ hc]

end Signs

end
end
end PolynomialVisits
