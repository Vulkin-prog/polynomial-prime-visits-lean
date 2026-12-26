module

public import PolynomialVisits.LogDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Moving the center of the fourth moment -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t u : ι → ℝ≥0} {p : (ι → ℕ) → ℝ}

variable {m y : ι → ℝ} {K j D : ℝ}

def fourthPrice (d : ℕ) (D K : ℝ) := 8 * (K + (d * D^2)^2)

theorem distance_shift (hd : ∀ i, |m i - y i| ≤ D) (x : ι → ℕ) :
    distanceSq y x ≤ 2 * (distanceSq m x + Fintype.card ι * D^2) := by
  have he (i : ι) : ((x i:ℝ) - y i)^2 ≤ 2 * (((x i:ℝ) - m i)^2 + D^2) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    rw [sq_abs] at hh
    nlinarith [sq_nonneg (((x i:ℝ) - m i) - (m i - y i))]
  have h := sum_le_sum (s := univ) (fun i _ ↦ he i)
  rwa [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h

theorem Fourth.shift (hp : MassOne p) (hK : Fourth p m j K) (hj : 1 ≤ j)
    (hd : ∀ i, |m i - y i| ≤ D) : Fourth p y j (fourthPrice (Fintype.card ι) D K) := by
  let c := Fintype.card ι * D^2
  intro s
  have he (x : ι → ℕ) :
      p x * distanceSq y x ^ 2 ≤ 8 * (p x * distanceSq m x ^ 2 + p x * c^2) := by
    have hh : distanceSq y x ^ 2 ≤ (2 * (distanceSq m x + c))^2 :=
      pow_le_pow_left₀ (distanceSq_nonneg _ _) (distance_shift hd x) _
    have hb : distanceSq y x ^ 2 ≤ 8 * (distanceSq m x ^ 2 + c^2) := by
      nlinarith [sq_nonneg (distanceSq m x - c)]
    refine (mul_le_mul_of_nonneg_left hb (hp.nonneg x)).trans_eq ?_
    ring
  refine (sum_le_sum (s := s) fun x _ ↦ he x).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul]
  have h := mul_le_mul_of_nonneg_right ((hp.bound s).trans (one_le_pow₀ hj (n := 2))) (sq_nonneg c)
  change _ ≤ 8 * (K + c^2) * j^2
  linarith [hK s]

theorem unweighted_kl (hp : MassOne p) (ht : ∀ i, 0 < (t i:ℝ))
    {E : ℝ} (h : LogMoment p (poissonWeight t) E) :
    FiniteKL p (poissonWeight t) ∧ KL p (poissonWeight t) ≤ 1 + E := by
  have hh : ∀ s : Finset (ι → ℕ), ∑ x ∈ s, psi (p x) (poissonWeight t x) ≤ 1 + E := by
    intro s
    have he (x : ι → ℕ) : psi (p x) (poissonWeight t x) ≤
        poissonWeight t x + p x * score (p x) (poissonWeight t x)^2 := by
      let q := poissonWeight t x
      have hl : log (p x / q) ≤ score (p x) q ^ 2 := by
        have h1 := le_max_left (log (p x/q)) (0:ℝ)
        have h2 := le_max_right (log (p x/q)) (0:ℝ)
        unfold score
        nlinarith [sq_nonneg (max (log (p x / q)) 0)]
      unfold psi
      dsimp only [q] at hl
      linarith [hp.nonneg x, mul_le_mul_of_nonneg_left hl (hp.nonneg x)]
    refine (sum_le_sum fun x _ ↦ he x).trans ?_
    rw [sum_add_distrib]
    exact add_le_add ((poisson_matched t).bound s) (h s)
  have he := summable_of_sum_le (f := fun x ↦ psi (p x) (poissonWeight t x))
    (fun x ↦ psi_nonneg (hp.nonneg x) (poissonWeight_pos ht x)) hh
  have hq := (poisson_matched t).toMassOne
  have hk : FiniteKL p (poissonWeight t) := by
    unfold FiniteKL
    simpa only [Pi.add_apply, Pi.sub_apply, psi, add_sub_cancel_right, sub_add_cancel]
      using (he.sub hq.total.summable).add hp.total.summable
  exact ⟨hk, (hp.psi_series hq hk).tsum_eq.ge.trans (he.tsum_le_of_sum_le hh)⟩

end
end
end PolynomialVisits
