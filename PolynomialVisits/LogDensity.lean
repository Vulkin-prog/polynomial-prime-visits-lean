module

public import PolynomialVisits.LogCell
public import PolynomialVisits.PoissonProjection
public import PolynomialVisits.EntropySplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A bound for the logarithmic moment on the product lattice -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t u : ι → ℝ≥0} {p : (ι → ℕ) → ℝ}

variable {H B j P : ℝ}

def distanceSq (y : ι → ℝ) (x : ι → ℕ) := ∑ i, ((x i:ℝ) - y i)^2

theorem distanceSq_nonneg (y : ι → ℝ) (x : ι → ℕ) : 0 ≤ distanceSq y x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem no_small_mass (hj : 1 ≤ j) (hh : 0 < H) (ht : ∀ i, H*j ≤ (t i:ℝ))
    (hu : ∀ i, (t i:ℝ) ≤ B*j) (x : ι → ℕ) :
    -log (poissonWeight t x) ≤
      Fintype.card ι * (log j/2 + (1+B/2)) +
        (1/H + 1/2) * (distanceSq (fun i ↦ t i) x / j) := by
  have hp (i : ι) : 0 < (t i:ℝ) := lt_of_lt_of_le (mul_pos hh (by linarith)) (ht i)
  have he := sum_le_sum (s := univ) (fun i _ ↦ log_cell hj hh (ht i) (hu i) (x i))
  rw [sum_neg_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← sum_div] at he
  rw [poissonWeight, log_prod (fun i _ ↦ (mass_pos (hp i) _).ne')]
  exact he

def logBase (d : ℕ) (B P : ℝ) := 1 + P + d * (1+B/2)
def logSlope (H : ℝ) := 1/H + 1/2

theorem score_bound (hj : 1 ≤ j) (hh : 0 < H) (hb : 0 ≤ B)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (hu : ∀ i, (t i:ℝ) ≤ B*j)
    (hp : MassOne p) (x : ι → ℕ) (hP : p x * (√j)^Fintype.card ι ≤ P) :
    score (p x) (poissonWeight t x) ≤
      logBase (Fintype.card ι) B P + logSlope H * (distanceSq (fun i ↦ t i) x / j) := by
  have hj' : 0 < j := by linarith
  have hp' := hp.nonneg x
  have hP' : 0 ≤ P := le_trans (by positivity) hP
  have h0 := distanceSq_nonneg (fun i ↦ (t i:ℝ)) x
  have hg : 0 ≤ (1/H + 1/2) * (distanceSq (fun i ↦ (t i:ℝ)) x / j) := by positivity
  unfold score logBase logSlope
  rw [add_assoc 1 P, add_assoc, add_le_add_iff_left]
  refine max_le ?_ (by positivity)
  rcases hp'.eq_or_lt with h|h
  · rw [← h, zero_div, log_zero]
    positivity
  have hl := log_le_sub_one_of_pos (show 0 < p x * (√j)^Fintype.card ι by positivity)
  rw [log_mul h.ne' (by positivity), log_pow, log_sqrt hj'.le] at hl
  have hq := poissonWeight_pos (r := t) (fun i ↦ lt_of_lt_of_le (mul_pos hh hj') (ht i)) x
  rw [log_div h.ne' hq.ne']
  linarith [no_small_mass hj hh ht hu x]

def Fourth (p : (ι → ℕ) → ℝ) (y : ι → ℝ) (j K : ℝ) :=
  ∀ s : Finset (ι → ℕ), ∑ x ∈ s, p x * distanceSq y x ^ 2 ≤ K * j^2

def logPrice (d : ℕ) (H B P K : ℝ) :=
  2 * (logBase d B P ^ 2 + logSlope H ^ 2 * K)

theorem log_moment {K : ℝ} (hj : 1 ≤ j) (hh : 0 < H) (hb : 0 ≤ B)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (hu : ∀ i, (t i:ℝ) ≤ B*j)
    (hp : MassOne p) (hP : ∀ x, p x * (√j)^Fintype.card ι ≤ P)
    (hK : Fourth p (fun i ↦ t i) j K) :
    LogMoment p (poissonWeight t) (logPrice (Fintype.card ι) H B P K) := by
  intro s
  let c := logBase (Fintype.card ι) B P
  let a := logSlope H
  let f := distanceSq (fun i ↦ (t i:ℝ))
  have hj' : 0 < j := by linarith
  have he (x : ι → ℕ) : p x * score (p x) (poissonWeight t x) ^ 2 ≤
      2 * (c^2 * p x + (a^2 / j^2) * (p x * f x ^ 2)) := by
    have hu' : score (p x) (poissonWeight t x) ≤ c + a * (f x/j) :=
      score_bound hj hh hb ht hu hp x (hP x)
    have h := pow_le_pow_left₀ (show 0 ≤ score (p x) (poissonWeight t x)
      by unfold score; positivity) hu' 2
    have h' : score (p x) (poissonWeight t x)^2 ≤ 2*(c^2 + (a*(f x/j))^2) := by
      nlinarith [sq_nonneg (c-a*(f x/j))]
    refine (mul_le_mul_of_nonneg_left h' (hp.nonneg x)).trans_eq ?_
    ring
  refine (sum_le_sum (s := s) fun x _ ↦ he x).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (hp.bound s) (sq_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left (hK s) (show 0 ≤ a^2/j^2 by positivity)
  rw [mul_one] at h1
  rw [show (a^2/j^2) * (K * j^2) = a^2*K by field_simp] at h2
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)

end
end
end PolynomialVisits
