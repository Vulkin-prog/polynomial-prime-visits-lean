module

public import PolynomialVisits.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The translated Poisson remainder in §7 -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → ℝ≥0}
  {δ R : ℝ} {a : ι} {w : ι → ℤ}

/-- The product Poisson law on the full integer lattice. -/
def qMass (t : ι → ℝ≥0) : (ι → ℤ) → ℝ := extendCounts (poissonWeight t)

def qC (t : ι → ℝ≥0) (x : ι → ℤ) := (qMass t x : ℂ)

def delta (a : ι) (g : (ι → ℤ) → ℂ) (x : ι → ℤ) :=
  g (x - Pi.single a 1) - g x

def correction (t : ι → ℝ≥0) (ξ : ι → ℂ) (x : ι → ℤ) :=
  ∑ a, ξ a * delta a (qC t) x

def remainder (t : ι → ℝ≥0) (w : ι → ℤ) (x : ι → ℤ) :=
  qC t (x-w) - qC t x - correction t (fun a ↦ w a) x

omit [DecidableEq ι] in
theorem qMass_eq {x : ι → ℤ} (hx : ∀ a, 0 ≤ x a) :
    qMass t x = poissonWeight t (countsOf x) := extendCounts_eq _ hx

omit [Fintype ι] in
theorem counts_sub_one {x : ι → ℤ} (ha : 0 < x a) :
    bump a (countsOf (x - Pi.single a 1)) = countsOf x := by
  funext b
  by_cases hb : b = a
  · subst b
    rw [bump_same, countsOf, Pi.sub_apply, Pi.single_eq_same, countsOf]
    omega
  · rw [bump_other hb, countsOf, Pi.sub_apply, Pi.single_eq_of_ne hb, sub_zero]
    rfl

theorem score_eq (ht : 0 < (t a : ℝ)) {x : ι → ℤ}
    (hx : ∀ b, 0 ≤ x b) (ha : 0 < x a) :
    delta a (qC t) x = poissonScore t a (countsOf x) := by
  have hn (b : ι) : 0 ≤ (x - Pi.single a 1 : ι → ℤ) b := by
    by_cases h : b = a
    · subst b
      rw [Pi.sub_apply, Pi.single_eq_same]
      omega
    · simpa only [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero] using hx b
  have he := score_bump ht (countsOf (x - Pi.single a 1))
  rw [counts_sub_one ha] at he
  rw [delta, qC, qC, qMass_eq hx, qMass_eq hn, he]

theorem box_pos (ht : ∀ b, 0 < (t b : ℝ)) (hsmall : ∀ b, 4 * R ≤ (t b : ℝ))
    {x : ι → ℤ} (hx : x ∈ box t R) (a : ι) : 0 < x a := by
  have hh := (abs_le.mp (mem_box.mp hx a)).1
  have hp : (0 : ℝ) < x a := by linarith [hsmall a, ht a]
  exact_mod_cast hp

theorem remainder_eq (ht : ∀ b, 0 < (t b : ℝ)) (hw : (length₁ w : ℝ) ≤ R)
    (hsmall : ∀ b, 4 * R ≤ (t b : ℝ)) {x : ι → ℤ} (hx : x ∈ box t R) :
    remainder t w x = residual t (-w) (countsOf x) (countsOf (x-w)) := by
  have hp := box_pos ht hsmall hx
  have he (b) := (hp b).le
  have hl := (shifted_band hw hsmall hx).1
  unfold remainder residual qC correction
  rw [qMass_eq he, qMass_eq hl]
  have hs : (∑ a, ((-w) a : ℂ) * poissonScore t a (countsOf x)) =
      - ∑ a, (w a : ℂ) * delta a (qC t) x := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Pi.neg_apply, Int.cast_neg, neg_mul, score_eq (ht a) he (hp a)]
  rw [hs, sub_eq_add_neg, sub_eq_add_neg]

/-- Equation (secondorder), squared. No regularity across different times
is needed here. -/
theorem second_order (hδ : 0 < δ) {j : ℕ} (hj : 0 < (j : ℝ))
    (hsmall : ∀ a, 4 * (δ * j) ≤ (t a : ℝ)) (hw : (length₁ w : ℝ) ≤ δ * j) :
    errorSq (box t (δ * j)) (qMass t) (remainder t w) ≤
      3 * 8 ^ length₁ w * ((8 * (1 / (4 * δ)) + 24) * ((1 / (4 * δ)) / j^2)) := by
  have ht (a) : 0 < (t a : ℝ) := lt_of_lt_of_le (by positivity) (hsmall a)
  have he (a) : (j : ℝ) ≤ 1 / (4 * δ) * (t a : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith [hsmall a]
  have h := second_walk ht hj (by positivity : 0 ≤ 1 / (4 * δ)) he
    (box_inj (by positivity) hsmall)
    (fun _ hx ↦ (box_band (by positivity) hsmall hx).2)
    (fun _ hx ↦ (shifted_band hw hsmall hx).2)
    (box_displacement hw hsmall)
  rw [length₁_neg] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun x hx ↦ ?_
  rw [remainder_eq ht hw hsmall hx, qMass_eq (fun b ↦ (box_pos ht hsmall hx b).le)]

end
end
end PolynomialVisits
