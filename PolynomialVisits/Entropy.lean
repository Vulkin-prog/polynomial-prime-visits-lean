module

public import PolynomialVisits.Divergence
public import PolynomialVisits.GridMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Relative entropy on discrete supports and total variation -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {X : Type*} {p q : X → ℝ} {a b d : ℝ}

structure MassOne (p : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : HasSum p 1

/-- Absolute continuity on a discrete space. -/
def Dominated (p q : X → ℝ) := ∀ x, 0 < p x → 0 < q x

/-- The conventions at zero are used under `Dominated p q` and summability. -/
def KL (p q : X → ℝ) := ∑' x, p x * log (p x / q x)

def TV (p q : X → ℝ) := (∑' x, |p x - q x|) / 2

def FiniteKL (p q : X → ℝ) := Summable (fun x ↦ p x * log (p x / q x))

theorem MassOne.psi_series (hp : MassOne p) (hq : MassOne q) (hk : FiniteKL p q) :
    HasSum (fun x ↦ psi (p x) (q x)) (KL p q) := by
  have hh := ((Summable.hasSum hk).sub hp.total).add hq.total
  rw [sub_add_cancel] at hh
  exact hh

theorem FiniteKL.of_finite {t : Finset X} (hp : ∀ x ∉ t, p x = 0) (q : X → ℝ) : FiniteKL p q :=
  summable_of_ne_finset_zero (s := t) fun x hx ↦ by rw [hp x hx, zero_mul]

theorem psi_root (ha : 0 ≤ a) (hb : 0 < b) : (√a - √b)^2 ≤ psi a b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [psi, sq_sqrt hb.le]
  have hs := log_le_sub_one_of_pos (show 0 < √b / √a by positivity)
  have he : a * (√b / √a) = √a * √b := by
    have := sqrt_pos_of_pos ha
    field_simp
    rw [sq_sqrt ha.le]
  rw [log_div (by positivity) (by positivity), log_sqrt hb.le, log_sqrt ha.le] at hs
  rw [sub_sq, sq_sqrt ha.le, sq_sqrt hb.le, psi, log_div ha.ne' hb.ne']
  have hh := mul_le_mul_of_nonneg_left hs ha.le
  rw [mul_sub a _ 1, he] at hh
  linarith

theorem Dominated.root (hd : Dominated p q) (hp : MassOne p) (hq : MassOne q) (x : X) :
    (√(p x) - √(q x)) ^ 2 ≤ psi (p x) (q x) := by
  rcases (hp.nonneg x).eq_or_lt with hx|hx
  · rw [← hx]
    simp [psi, sq_sqrt (hq.nonneg x)]
  · exact psi_root hx.le (hd x hx)

theorem Dominated.psi (hd : Dominated p q) (hp : MassOne p) (hq : MassOne q) (x : X) :
    0 ≤ psi (p x) (q x) :=
  (sq_nonneg _).trans (hd.root hp hq x)

theorem kl_nonneg (hp : MassOne p) (hq : MassOne q) (hd : Dominated p q)
    (hk : FiniteKL p q) : 0 ≤ KL p q :=
  HasSum.nonneg (hd.psi hp hq) (hp.psi_series hq hk)

theorem TV_nonneg (p q : X → ℝ) : 0 ≤ TV p q :=
  div_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (by norm_num)

theorem MassOne.bound (hp : MassOne p) (T : Finset X) : ∑ x ∈ T, p x ≤ 1 :=
  (hp.total.summable.sum_le_tsum T fun x _ ↦ hp.nonneg x).trans_eq hp.total.tsum_eq

/-- A direct comparison through the distance between the square roots.
No sharp constant in Pinsker's inequality is needed. -/
theorem tv_sq_le (hp : MassOne p) (hq : MassOne q) (hd : Dominated p q)
    (hk : FiniteKL p q) : TV p q ^ 2 ≤ KL p q := by
  apply (le_sqrt (TV_nonneg p q) (kl_nonneg hp hq hd hk)).mp
  rw [TV, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _)
  intro s
  let f x := |√(p x) - √(q x)|
  let g x := √(p x) + √(q x)
  have he (x : X) : |p x - q x| = f x * g x := by
    unfold f g
    rw [← abs_of_nonneg (show 0 ≤ √(p x) + √(q x) by positivity)]
    rw [← abs_mul, mul_comm, ← sq_sub_sq, sq_sqrt (hp.nonneg _), sq_sqrt (hq.nonneg _)]
  have hf : ∑ x ∈ s, f x ^ 2 ≤ KL p q := by
    have hh := hp.psi_series hq hk
    refine le_trans (b := ∑ x ∈ s, psi (p x) (q x)) ?_
      ((hh.summable.sum_le_tsum s (fun x _ ↦ hd.psi hp hq x)).trans_eq hh.tsum_eq)
    exact sum_le_sum fun x _ ↦ by simp only [f, sq_abs]; exact hd.root hp hq x
  have hg : ∑ x ∈ s, g x ^ 2 ≤ 4 := by
    refine (sum_le_sum (s := s) (g := fun x ↦ 2 * p x + 2 * q x) (fun x _ ↦ ?_)).trans ?_
    · unfold g
      nlinarith [sq_sqrt (hp.nonneg x), sq_sqrt (hq.nonneg x),
        sq_nonneg (√(p x) - √(q x))]
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith [hp.bound s, hq.bound s]
  simp_rw [he]
  refine (sum_mul_le_sqrt_mul_sqrt s f g).trans ?_
  exact mul_le_mul (sqrt_le_sqrt hf) (sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
    (sqrt_nonneg _) (sqrt_nonneg _)

end
end
end PolynomialVisits
