module

public import PolynomialVisits.Steps
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The row estimate in §6

Only monotonicity and growth over one fixed stride are needed. In
particular, local stretches of zero increments cause no singularity.
-/

namespace PolynomialVisits
open Real Finset

@[expose] public section
noncomputable section

variable {ι : Type*} {L M h : ℕ}

/-- Sufficient assumptions on the coordinate intensities in a finite window. -/
structure Rates (t : ι → ℕ → ℝ) (L M h : ℕ) : Prop where
  start : 1 ≤ L
  pos : ∀ a i, i ∈ Icc L M → 0 < t a i
  mono : ∀ a i j, L ≤ i → i ≤ j → j ≤ M → t a i ≤ t a j
  grow : ∀ a i, L ≤ i → i + h ≤ M → t a i * (1 + 1 / i) ≤ t a (i+h)

/-- If the slopes are at least one, an integer stride `h ≥ 1 + 3*E`
works for an additive error bounded by `E`. -/
theorem Rates.of_affine {t : ι → ℕ → ℝ} (b : ι → ℝ) (hb : ∀ a, 1 ≤ b a)
    {E : ℝ} (hE : 0 ≤ E) (hh : 1 + 3 * E ≤ h) (hl : 1 ≤ L)
    (hp : ∀ a i, i ∈ Icc L M → 0 < t a i)
    (hm : ∀ a i j, L ≤ i → i ≤ j → j ≤ M → t a i ≤ t a j)
    (he : ∀ a i, i ∈ Icc L M → |t a i - b a * i| ≤ E) : Rates t L M h := by
  refine ⟨hl, hp, hm, ?_⟩
  intro a i hi hi'
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hl.trans hi
  have ip := lt_of_lt_of_le zero_lt_one h1
  have hui := (abs_le.mp (he a i (mem_Icc.mpr ⟨hi, by omega⟩))).2
  have hli := (abs_le.mp (he a (i+h) (mem_Icc.mpr ⟨by omega, hi'⟩))).1
  push_cast at hli
  have hh' : 3 * E ≤ b a * (h - 1 : ℝ) := by
    exact le_trans (by linarith : 3 * E ≤ (h - 1 : ℝ))
      (le_mul_of_one_le_left (by linarith) (hb a))
  have hs : t a i / i ≤ b a + E := by
    apply (div_le_iff₀ ip).mpr
    nlinarith [le_mul_of_one_le_right hE h1]
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
  linarith

variable [Fintype ι]

/-- Matrix coefficient in the ordered Charlier correlation formula. -/
def corr (t : ι → ℕ → ℝ) (α : ι → ℕ) (i j : ℕ) : ℝ :=
  ∏ a, (√(t a (min i j) / t a (max i j))) ^ α a

/-- This weight vanishes for the constant polynomial. -/
def chaosWeight (α : ι → ℕ) (i : ℕ) : ℝ :=
  min 1 (((∑ a, α a : ℕ) : ℝ) / i)

variable {t : ι → ℕ → ℝ} (α : ι → ℕ)

theorem corr_symm (t : ι → ℕ → ℝ) (i j : ℕ) : corr t α i j = corr t α j i := by
  simp only [corr, min_comm i j, max_comm i j]

theorem corr_nonneg (t : ι → ℕ → ℝ) (i j : ℕ) : 0 ≤ corr t α i j :=
  prod_nonneg fun _ _ ↦ pow_nonneg (sqrt_nonneg _) _

theorem chaosWeight_nonneg (i : ℕ) : 0 ≤ chaosWeight α i :=
  le_min zero_le_one (by positivity)

theorem chaosWeight_anti {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    chaosWeight α j ≤ chaosWeight α i := by
  have ih : (0 : ℝ) < i := by exact_mod_cast hi
  exact min_le_min le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ih (by exact_mod_cast hij))

variable (ht : Rates t L M h)
include ht

theorem corr_le_one {i j : ℕ} (hi : i ∈ Icc L M) (hj : j ∈ Icc L M) :
    corr t α i j ≤ 1 := by
  obtain ⟨il, im⟩ := mem_Icc.mp hi
  obtain ⟨jl, jm⟩ := mem_Icc.mp hj
  apply prod_le_one₀ (fun _ _ ↦ pow_nonneg (sqrt_nonneg _) _)
  intro a _
  apply pow_le_one₀ (sqrt_nonneg _)
  exact sqrt_le_one.mpr ((div_le_one (ht.pos a _ (mem_Icc.mpr ⟨by omega, by omega⟩))).mpr
    (ht.mono a _ _ (by omega) (by omega) (by omega)))

theorem corr_mul {i j k : ℕ} (hi : L ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ M) :
    corr t α i j * corr t α j k = corr t α i k := by
  simp only [corr, min_eq_left hij, max_eq_right hij, min_eq_left hjk, max_eq_right hjk,
    min_eq_left (hij.trans hjk), max_eq_right (hij.trans hjk)]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun a _ ↦ ?_
  have h1 := ht.pos a i (mem_Icc.mpr ⟨hi, by omega⟩)
  have h2 := ht.pos a j (mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [← mul_pow, ← sqrt_mul (div_pos h1 h2).le, div_mul_div_cancel₀ h2.ne']

theorem corr_bernoulli {i : ℕ} (hi : L ≤ i) (him : i+h ≤ M) :
    corr t α i (i+h) ^ 2 * (1 + ((∑ a, α a : ℕ) : ℝ) / i) ≤ 1 := by
  have hip : (0 : ℝ) < i := by exact_mod_cast ht.start.trans hi
  calc
    _ ≤ corr t α i (i+h) ^ 2 * (1 + 1 / (i : ℝ)) ^ (∑ a, α a) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [div_eq_mul_one_div (↑(∑ a, α a) : ℝ)]
      exact one_add_mul_le_pow (by linarith [one_div_pos.mpr hip]) _
    _ ≤ 1 := by
      rw [corr, min_eq_left (Nat.le_add_right i h), max_eq_right (Nat.le_add_right i h),
        ← prod_pow, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_le_one₀ (fun _ _ ↦ by positivity) fun a _ ↦ ?_
      have p := ht.pos a i (mem_Icc.mpr ⟨hi, by omega⟩)
      have q := ht.pos a (i+h) (mem_Icc.mpr ⟨by omega, him⟩)
      rw [← pow_mul, mul_comm (α a) 2, pow_mul, sq_sqrt (div_pos p q).le, ← mul_pow]
      apply pow_le_one₀ (by positivity)
      rw [div_mul_eq_mul_div]
      exact (div_le_one q).mpr (ht.grow a i hi him)

theorem chaosWeight_le_drop {i : ℕ} (hi : L ≤ i) (him : i+h ≤ M) :
    chaosWeight α i ≤ 4 * (1 - corr t α i (i+h)) := by
  have h1 := corr_bernoulli α ht hi him
  have h2 := corr_le_one α ht (i := i) (j := i+h)
    (mem_Icc.mpr ⟨hi, by omega⟩) (mem_Icc.mpr ⟨by omega, him⟩)
  let r := corr t α i (i+h)
  have h3 : 0 ≤ 1 - r ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (corr_nonneg α t _ _) h2)
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ)
    (((∑ a, α a : ℕ) : ℝ) / i)) (sq_nonneg r)
  have h5 := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ)
    (((∑ a, α a : ℕ) : ℝ) / i)) h3
  unfold chaosWeight
  dsimp [r] at h4 h5
  linarith [sq_nonneg (1 - corr t α i (i+h))]

/-- Equation (chrow), with the uniform constant `8h`. The endpoints
are arbitrary, and the bound is independent of the number of coordinates. -/
theorem corr_row {j : ℕ} (hj : j ∈ Icc L M) :
    ∑ i ∈ Icc L M, chaosWeight α i * corr t α j i ≤ 8 * h := by
  obtain ⟨hl, hm⟩ := mem_Icc.mp hj
  rw [show (8 : ℝ) * h = 2 * (4 * h) by ring]
  refine sum_two_sided (h := h) hj _ (corr t α j) (fun i hi ↦ corr_le_one α ht hj hi)
    (by norm_num : (0 : ℝ) ≤ 4) ?_ ?_ ?_
  · intro i _
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by norm_num : (1 : ℝ) ≤ 4))
      (corr_nonneg α _ _ _)
  · intro i ih hh
    have h1 := (chaosWeight_anti α (ht.start.trans ih) (Nat.le_add_right i h)).trans
      (chaosWeight_le_drop α ht ih (hh.trans hm))
    have h2 := corr_mul α ht ih (Nat.le_add_right i h) hh hm
    rw [corr_symm α t j (i+h), corr_symm α t j i, ← h2]
    exact (mul_le_mul_of_nonneg_right h1 (corr_nonneg α _ _ _)).trans_eq (by ring)
  · intro i ih hh
    have h1 := chaosWeight_le_drop α ht (hl.trans ih.le) hh
    have h2 := corr_mul α ht hl ih.le (Nat.le_add_right i h) hh
    rw [← h2]
    exact (mul_le_mul_of_nonneg_right h1 (corr_nonneg α _ _ _)).trans_eq (by ring)

end
end
end PolynomialVisits
