module

public import PolynomialVisits.PoissonReverse
public import PolynomialVisits.ShiftBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Comparison of the shifted and original probabilities -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t u : ι → ℝ≥0} {f g : (ι → ℕ) → ℝ} {a b : ℝ}

variable {D H R : ℝ} {j : ℕ}

theorem log_mass_ratio {s t : ℝ} (ht : 0 < t) (hs : 0 < s) (n : ℕ) :
    log (mass t n / mass s n) = s - t + n * log (t/s) := by
  unfold mass
  rw [div_div_div_cancel_right₀ (by positivity), mul_div_mul_comm,
    ← exp_sub, ← div_pow, log_mul (exp_pos _).ne' (by positivity),
    log_exp, log_pow]
  ring

theorem scalar_comparison {s t : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hd : |s-t| ≤ D) {n : ℕ} (hn : (n:ℝ) ≤ 4*s) :
    mass t n ≤ exp (5*D) * mass s n := by
  have hp : 0 < mass s n := by unfold mass; positivity
  have hq : 0 < mass t n := by unfold mass; positivity
  rw [← div_le_iff₀ hp, ← log_le_iff_le_exp (by positivity), log_mass_ratio ht hs]
  have h1 := (abs_le.mp hd)
  have h2 : log (t / s) ≤ D / s := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hs.ne']
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have h3 := mul_le_mul h2 hn (Nat.cast_nonneg n)
    (div_nonneg ((abs_nonneg _).trans hd) hs.le)
  rw [mul_left_comm _ (4:ℝ), div_mul_cancel₀ _ hs.ne', mul_comm (log _)] at h3
  linarith

def comparisonFactor (d : ℕ) (D : ℝ) := exp (5 * D * d)

theorem weight_comparison (ht : ∀ i, 0 < (t i:ℝ)) (hu : ∀ i, 0 < (u i:ℝ))
    (hd : ∀ i, |(u i:ℝ) - t i| ≤ D) (x : ι → ℕ) (hx : ∀ i, (x i:ℝ) ≤ 4 * (u i:ℝ)) :
    poissonWeight t x ≤ comparisonFactor (Fintype.card ι) D * poissonWeight u x := by
  have h := prod_le_prod₀ (s := univ) (f := fun i ↦ mass (t i) (x i))
    (g := fun i ↦ exp (5*D) * mass (u i) (x i))
    (fun _ _ ↦ by unfold mass; positivity)
    (fun i _ ↦ scalar_comparison (ht i) (hu i) (hd i) (hx i))
  rwa [prod_mul_distrib, prod_const, card_univ, ← exp_natCast_mul, mul_comm _ (5*D)] at h

def shiftPrice (d : ℕ) (D H : ℝ) := d * (D^2 / H)

theorem reverse_estimate (hh : 0 < H) (hj : 0 < (j:ℝ))
    (hd : ∀ i, |(u i:ℝ) - t i| ≤ D) (hg : ∀ i, H*j ≤ (u i:ℝ)) :
    reverseCost t u ≤ shiftPrice (Fintype.card ι) D H / j := by
  have hc (i : ι) : displacementRate t u i ^ 2 / u i ≤ D^2 / (H*j) := by
    rw [displacementRate, ← sq_abs]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2)
      (u i).coe_nonneg).trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hg i))
  have h := sum_le_sum (s := univ) fun i _ ↦ hc i
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc] at h
  unfold reverseCost sharpCost shiftPrice
  rw [← mul_div_assoc, div_div]
  exact h

def inversePrice (d : ℕ) (D H : ℝ) :=
  exp (shiftPrice d D H) * shiftPrice d D H ^ 2

theorem reverse_finite (ht : ∀ i, 0 < (t i:ℝ)) (hh : 0 < H) (hj : 0 < j)
    (hd : ∀ i, |(u i:ℝ) - t i| ≤ D) (hg : ∀ i, H*j ≤ (u i:ℝ)) (T : Finset (ι → ℕ)) :
    ∑ x ∈ T, tangentError t u x ^ 2 / poissonWeight u x ≤
      inversePrice (Fintype.card ι) D H * (1 / (j:ℝ)^2) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hu (i : ι) : 0 < (u i:ℝ) := lt_of_lt_of_le (by positivity) (hg i)
  have he := reverse_chi_sq ht hu
  have h := he.summable.sum_le_tsum T fun x _ ↦ div_nonneg (sq_nonneg _)
    (poissonWeight_nonneg _ x)
  rw [he.tsum_eq] at h
  have hc := reverse_estimate hh hj' hd hg
  have hp := hc.trans (div_le_self (show 0 ≤ shiftPrice (Fintype.card ι) D H by
    unfold shiftPrice; positivity) (by exact_mod_cast hj : 1 ≤ (j:ℝ)))
  refine (h.trans (reverse_bound _)).trans ?_
  have hq := pow_le_pow_left₀ (show 0 ≤ reverseCost t u from sharpCost_nonneg _ _) hc 2
  refine (mul_le_mul (exp_le_exp.mpr hp) hq (sq_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [div_pow, inversePrice]
  ring

end
end
end PolynomialVisits
