module

public import PolynomialVisits.ShortSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Balancing the number of bisections against a superexponential tail -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

def stages (P : ℝ) (n : ℕ) (p : ℕ) := P*ell n ≤ (p+1:ℝ) * 2^p

theorem stages_exists (P : ℝ) (n : ℕ) : ∃ p, stages P n p := by
  obtain ⟨p,hp⟩ := exists_nat_gt (P*ell n)
  exact ⟨p,le_trans hp.le ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))⟩

def depth (P : ℝ) (n : ℕ) := Nat.find (stages_exists P n)

def secondLog (n : ℕ) := 1 + log (ell n)

def rate (n : ℕ) := √(ell n * secondLog n / √n)

def depthPrice (P : ℝ) := (log (4*P) + 1) / log 2 + 1

variable {P : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ P)

theorem depth_ge (P : ℝ) (n : ℕ) : P*ell n ≤ ((depth P n:ℝ)+1) * 2^depth P n :=
  Nat.find_spec (stages_exists P n)

theorem depth_size (p : ℕ) : (p:ℝ)+1 ≤ 2^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) p]

include hn in
theorem secondLog_one : 1 ≤ secondLog n := le_add_of_nonneg_right (log_nonneg (ell_one hn))

include hn in
theorem rate_pos : 0 < rate n := by
  have h := zero_lt_one.trans_le (ell_one hn)
  have he := zero_lt_one.trans_le (secondLog_one hn)
  have h₀ : 0 < n := hn
  unfold rate; positivity

include hp in
theorem depthPrice_one : 1 ≤ depthPrice P := by
  have hh := log_nonneg (show 1 ≤ 4*P by linarith)
  have ha := log_pos (show (1:ℝ) < 2 by norm_num)
  exact le_add_of_nonneg_left (by positivity)

include hn hp in
theorem depth_le : ((depth P n:ℝ)+1) * 2^depth P n ≤ 4*P*ell n := by
  have he : 1 ≤ P*ell n := one_le_mul_of_one_le_of_one_le hp (ell_one hn)
  generalize h : depth P n = p
  cases p with
  | zero => norm_num;linarith
  | succ p =>
    have hh := Nat.find_min (stages_exists P n) (show p < depth P n from h.symm ▸ p.lt_succ_self)
    change ¬ P*ell n ≤ ((p:ℝ)+1) * 2^p at hh
    rw [pow_succ,Nat.cast_succ]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (by positivity : 0 ≤ (2:ℝ)^p)]

include hn hp in
theorem power_le : (2:ℝ)^depth P n ≤ 4*P*ell n :=
  (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
    (depth_le hn hp)

include hn hp in
theorem log_depth : (depth P n:ℝ)+1 ≤ depthPrice P * secondLog n := by
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  have he := zero_lt_one.trans_le (ell_one hn)
  have hu := zero_lt_one.trans_le hp
  have hh := log_le_log (by positivity) (power_le hn hp)
  rw [log_pow,log_mul (by positivity) he.ne'] at hh
  rw [depthPrice,add_mul,one_mul]
  refine add_le_add ?_ (secondLog_one hn)
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,secondLog]
  have hc := log_nonneg (show 1 ≤ 4*P by linarith)
  nlinarith [log_nonneg (ell_one hn)]

include hn hp in
theorem depth_cost :
    (2:ℝ)^depth P n * ((depth P n:ℝ)+1)^2 ≤
      4*P*depthPrice P*(ell n*secondLog n) := by
  have he := zero_lt_one.trans_le (ell_one hn)
  have hu := zero_lt_one.trans_le hp
  have hh := mul_le_mul (depth_le hn hp) (log_depth hn hp) (by positivity) (by positivity)
  linarith

include hn in
theorem level_le_rate : (√n)⁻¹ ≤ rate n := by
  have ht : 1 ≤ √n := one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hh := zero_lt_one.trans_le ht
  apply le_of_sq_le_sq _ (rate_pos hn).le
  have he := one_le_mul_of_one_le_of_one_le (ell_one hn) (secondLog_one hn)
  rw [rate,sq_sqrt (div_nonneg (zero_le_one.trans he) hh.le)]
  rw [inv_pow, inv_eq_one_div,div_le_div_iff₀ (by positivity) hh,one_mul,sq]
  exact (le_mul_of_one_le_right hh.le ht).trans (le_mul_of_one_le_left (by positivity) he)

include hn in
theorem rate_square :
    (√n * rate n)^2 * √n = n * (ell n * secondLog n) := by
  have hh := zero_lt_one.trans_le (ell_one hn)
  have ht := zero_lt_one.trans_le (secondLog_one hn)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [mul_pow,sq_sqrt hp.le,rate,sq_sqrt (by positivity),mul_assoc,div_mul_cancel₀ _ (by positivity)]

end Short

end
end
end PolynomialVisits
