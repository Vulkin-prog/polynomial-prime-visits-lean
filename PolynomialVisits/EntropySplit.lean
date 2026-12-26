module

public import PolynomialVisits.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # From a mixed quadratic and variation estimate to relative entropy -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {X : Type*} {p q : X → ℝ} {a b d : ℝ}

def LogMoment (p q : X → ℝ) (L : ℝ) :=
  ∀ s : Finset X, ∑ x ∈ s, p x * score (p x) (q x) ^ 2 ≤ L

def entropyPrice (A B L : ℝ) := 4*A + 2*B + √2 * √B * √L

theorem finite_split (s : Finset X) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    {A B L : ℝ} (f g : X → ℝ) (he : ∀ x, p x - q x = f x + g x)
    (hf : ∑ x ∈ s, f x ^ 2 / q x ≤ A) (hg : ∑ x ∈ s, |g x| ≤ B)
    (hl : LogMoment p q L) :
    ∑ x ∈ s, psi (p x) (q x) ≤ entropyPrice A B L := by
  let u x := √(2 * |g x|)
  let v x := √(p x) * score (p x) (q x)
  have hc : ∑ x ∈ s, u x * v x ≤ √2 * √B * √L := by
    have hu : ∑ x ∈ s, u x ^ 2 ≤ 2 * B := by
      simp only [u, sq_sqrt (by positivity : 0 ≤ 2 * |g _|), ← mul_sum]
      linarith
    have hv : ∑ x ∈ s, v x ^ 2 ≤ L := by
      simpa only [v, mul_pow, sq_sqrt (hp _)] using hl s
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact (sum_mul_le_sqrt_mul_sqrt s u v).trans
      (mul_le_mul (sqrt_le_sqrt hu) (sqrt_le_sqrt hv) (sqrt_nonneg _) (sqrt_nonneg _))
  have hh (x : X) : psi (p x) (q x) ≤ 4 * (f x ^ 2 / q x) + 2 * |g x| + u x * v x := by
    simpa only [u, v, show (2:ℝ)^2 = 4 by norm_num, show (2:ℝ)/(2-1) = 2 by norm_num] using
      psi_split (by norm_num : (1:ℝ) < 2) (hp x) (hq x) (he x)
  refine (sum_le_sum (s := s) fun x _ ↦ hh x).trans ?_
  simp only [sum_add_distrib, ← mul_sum, entropyPrice]
  linarith

theorem MassOne.entropy (hp : MassOne p) (hq : MassOne q) (hq' : ∀ x, 0 < q x)
    {A B L : ℝ} (f g : X → ℝ) (he : ∀ x, p x - q x = f x + g x)
    (hf : ∀ s : Finset X, ∑ x ∈ s, f x ^ 2 / q x ≤ A)
    (hg : ∀ s : Finset X, ∑ x ∈ s, |g x| ≤ B) (hl : LogMoment p q L) :
    FiniteKL p q ∧ KL p q ≤ entropyPrice A B L := by
  have hh s := finite_split s hp.nonneg hq' f g he (hf s) (hg s) hl
  have ht := summable_of_sum_le (f := fun x ↦ psi (p x) (q x))
    (fun x ↦ psi_nonneg (hp.nonneg x) (hq' x)) hh
  have hk : FiniteKL p q := by
    simp only [FiniteKL, psi] at *
    simpa only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_right, sub_add_cancel]
      using (ht.sub hq.total.summable).add hp.total.summable
  exact ⟨hk, (hp.psi_series hq hk).tsum_eq.ge.trans (ht.tsum_le_of_sum_le hh)⟩

end
end
end PolynomialVisits
