module

public import PolynomialVisits.MomentComparison
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Global Taylor bounds on the imaginary axis -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {μ : Measure ℝ} {q n : ℕ} {u t v B : ℝ}

def taylor (z : ℂ) (n : ℕ) := ∑ m ∈ range n, z^m / (m.factorial:ℂ)

/-- A global bound. If the argument is large compared to the order, one step
of induction suffices. The small range uses the exponential series estimate. -/
theorem taylor_bound (z : ℂ) (hz : ‖Complex.exp z‖ ≤ 1) (n : ℕ) :
    ‖Complex.exp z - taylor z n‖ ≤ 2 * (4 * ‖z‖)^n / (n.factorial:ℝ) := by
  induction n with
  | zero =>
    simp [taylor]
    linarith
  | succ n ih =>
    by_cases h : ‖z‖ / (↑(n+1).succ:ℝ) ≤ 1/2
    · refine (Complex.exp_bound' h).trans ?_
      rw [div_mul_eq_mul_div,mul_comm _ (2:ℝ)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)) _)
          (by norm_num)) (by positivity)
    have hh := (lt_div_iff₀ (by positivity)).mp (lt_of_not_ge h)
    push_cast at hh
    have hu : (n:ℝ)+1 ≤ 2 * ‖z‖ := by linarith
    have he : taylor z (n+1) = taylor z n + z^n / (n.factorial:ℂ) := sum_range_succ ..
    rw [he,← sub_sub]
    refine (norm_sub_le ..).trans ?_
    rw [norm_div,norm_pow,Complex.norm_natCast]
    have hn : ‖z‖^n ≤ (4*‖z‖)^n :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg z]) _
    refine (add_le_add ih (div_le_div_of_nonneg_right hn (Nat.cast_nonneg _))).trans ?_
    rw [← add_div,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hp : (0:ℝ) < n.factorial := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ (4*‖z‖)^n by positivity),
      mul_nonneg (norm_nonneg z) (show 0 ≤ (4*‖z‖)^n by positivity)]

theorem joint_factorial (q n : ℕ) :
    ((q+n).factorial:ℝ) ≤ 2^(q+n) * (q.factorial:ℝ) * (n.factorial:ℝ) := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (q+n) n))

def phase (t x : ℝ) : ℂ := Complex.exp ((t:ℂ) * x * Complex.I)
def mode (t : ℝ) (q : ℕ) (x : ℝ) := (x:ℂ)^q * phase t x
def jet (μ : Measure ℝ) (t : ℝ) (q : ℕ) := ∫ x, mode t q x ∂μ

@[simp] theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := by
  rw [phase,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

@[simp] theorem mode_norm (t x : ℝ) (q : ℕ) : ‖mode t q x‖ = |x|^q := by
  rw [mode,norm_mul,phase_norm,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs]

def coeff (u : ℝ) (m : ℕ) := ((u:ℂ)*Complex.I)^m / (m.factorial:ℂ)

theorem mode_approx (t u x : ℝ) (q n : ℕ) :
    ‖mode (t+u) q x - ∑ m ∈ range n, coeff u m * mode t (q+m) x‖ ≤
      (2 * (4 * |u|)^n / (n.factorial:ℝ)) * |x|^(q+n) := by
  let z := (u:ℂ)*x*Complex.I
  have he : phase (t+u) x = phase t x * Complex.exp z := by
    simp [phase,z,add_mul,Complex.exp_add]
  have ht : ∑ m ∈ range n, coeff u m * mode t (q+m) x = mode t q x * taylor z n := by
    rw [taylor,mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mode,mode,coeff,pow_add,show z = (u:ℂ) * Complex.I * x from by unfold z; ring,mul_pow]
    ring
  have hh' : mode (t+u) q x = mode t q x * Complex.exp z := by rw [mode,he,← mul_assoc,mode]
  rw [ht,hh',← mul_sub,norm_mul,mode_norm]
  have hh := taylor_bound z (phase_norm u x).le n
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  simp only [z,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one,pow_add,mul_pow]
  ring

end Occupation

end
end
end PolynomialVisits
