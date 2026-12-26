module

public import PolynomialVisits.ConditionalCells
public import PolynomialVisits.CutoffRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sieve parameters at a moving threshold -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}

def sieveParam (L M : ℝ) := min (exp M) (L/log L)

theorem log_cut (L M : ℝ) : log (cutAt (exp L) M) = L / exp M := by
  rw [cutAt,log_rpow (exp_pos _),log_exp,exp_neg,div_eq_mul_inv,mul_comm]

theorem half_log (hl : 0 < L) : log L ≤ L/2 := by
  have he := log_le_sub_one_of_pos (show 0 < L/2 by positivity)
  rw [log_div hl.ne' (by norm_num)] at he
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem large_time (hm : 32 ≤ M) : 48*M^4 ≤ exp M := by
  have hp : 0 < M := by linarith
  have hx := pow_le_pow_left₀ (by norm_num) hm 6
  have he := pow_div_factorial_le_exp M hp.le 10
  norm_num [Nat.factorial] at he hx
  nlinarith only [he,mul_le_mul_of_nonneg_right hx (show 0 ≤ M^4 by positivity),
    show 0 ≤ M^4 by positivity]

theorem time_room (hl : 0 < L) (hℓ : 0 < log L) (hm : 32 ≤ M)
    (hz : 3/2 ≤ cutAt (exp L) M) : 2*M^2 ≤ sieveParam L M := by
  have he := large_time hm
  have hp : 1 ≤ M := by linarith
  have h₀ : log (3/2) ≤ L/exp M :=
    (log_le_log (by norm_num) hz).trans_eq (log_cut L M)
  have h₁ := one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/2 by norm_num)
  norm_num at h₁
  have ha := (le_div_iff₀ (exp_pos _)).mp (h₁.trans h₀)
  have h₂ : 4*M^2 ≤ √L := le_sqrt_of_sq_le (by linarith)
  refine le_min ?_ ((le_div_iff₀ hℓ).mpr ?_)
  · nlinarith [show 1 ≤ M^2 from one_le_pow₀ hp,sq_nonneg (M^2-1)]
  have hw : log L ≤ 2*√L := by
    linarith [log_sqrt hl.le,log_le_sub_one_of_pos (sqrt_pos_of_pos hl)]
  nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg M),
    mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg L),sq_sqrt hl.le]

theorem condition_loss (hl : 0 < L) (hℓ : 0 < log L)
    (hm : 0 ≤ M) (hc : 0 ≤ c) :
    loss c (sieveParam L M) ≤ exp (-(c/2 * min (M*exp M) L)) := by
  have hu : 0 < L / log L := by positivity
  have hb (a : ℝ) (ha : 0 < a) : log a ≤ log (2+a) := log_le_log ha (by linarith)
  rw [loss,exp_le_exp,neg_le_neg_iff]
  have h : min (M * exp M) L ≤ 2 * sieveParam L M * log (2+sieveParam L M) := by
    rw [sieveParam]
    rcases le_total (exp M) (L/log L) with ha|ha
    · rw [min_eq_left ha]
      have ht := hb _ (exp_pos M)
      rw [log_exp] at ht
      refine (min_le_left _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left ht (exp_pos M).le,mul_nonneg hm (exp_pos M).le]
    · rw [min_eq_right ha]
      have ht := hb _ hu
      rw [log_div hl.ne' hℓ.ne'] at ht
      have hh := half_log hℓ
      refine (min_le_right _ _).trans ?_
      have he : L / log L * log L = L := div_mul_cancel₀ _ hℓ.ne'
      nlinarith [mul_le_mul_of_nonneg_left (show log L ≤ 2*log (2+L/log L)
        by linarith) hu.le]
  linarith [mul_le_mul_of_nonneg_left h hc]

end
end
end PolynomialVisits.Valuations
