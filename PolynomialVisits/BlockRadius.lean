module

public import PolynomialVisits.ProductLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common exponent for the tail of a vector shift -/

namespace PolynomialVisits.Blocks
open Finset Filter Real Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

universe u v w
variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {X : I → Type w} {p : ∀ i, (J i → ℕ) → ℝ} {a : ∀ i, J i → ℝ≥0}
    {y : ∀ i, J i → ℝ} {g : I → ℝ} {j : ℝ}

theorem radius_block [Nonempty I] (x : (Σ i, J i) → ℤ) :
    ∃ i, radius x ≤ Fintype.card I * radius (fun b ↦ x ⟨i,b⟩) := by
  let r := fun i ↦ radius (fun b ↦ x ⟨i,b⟩)
  obtain ⟨i,_,hi⟩ := exists_max_image univ r univ_nonempty
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have he (k : I) := pow_le_pow_left₀ (radius_nonneg _) (hi k (mem_univ k)) 2
  refine ⟨i,sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) (radius_nonneg _),?_⟩⟩
  rw [Fintype.sum_sigma,mul_pow]
  refine le_trans (b := ∑ _ : I, (r i)^2) (sum_le_sum fun k _ ↦ ?_) ?_
  · simpa only [r,radius,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] using he k
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith : (Fintype.card I:ℝ) ≤ (Fintype.card I:ℝ)^2)
    (sq_nonneg _)

theorem loss_resize {n x y c d : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (he : x ≤ n*y) (hd : c*(n*(2*n+1)) ≤ d) :
    loss d y ≤ loss c x := by
  have h₀ : 0 < n := by linarith
  have h₁ : 1/2 ≤ log (2+y) := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at hh
    exact le_trans (by linarith : 1/2 ≤ log (2:ℝ)) (log_le_log (by norm_num) (by linarith))
  have hl : log (2+x) ≤ (2*n+1) * log (2+y) := by
    refine le_trans (log_le_log (by linarith : 0 < 2+x)
      (by linarith : 2+x ≤ n * (2+y))) ?_
    rw [log_mul h₀.ne' (by linarith)]
    nlinarith [log_le_sub_one_of_pos h₀]
  apply exp_le_exp.mpr
  apply neg_le_neg
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left he hc) hl
    (log_nonneg (by linarith)) (by positivity)) ?_
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hy) (by linarith : 0 ≤ log (2+y)))
  ring

variable [Nonempty I]

def commonRate (d : I → ℝ) :=
  univ.inf' univ_nonempty d / (Fintype.card I * (2*(Fintype.card I:ℝ)+1))

theorem common_pos (d : I → ℝ) (hd : ∀ i, 0 < d i) : 0 < commonRate d :=
  div_pos ((lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hd i) (by positivity)

theorem common_mul (d : I → ℝ) (i : I) :
    commonRate d * (Fintype.card I * (2*(Fintype.card I:ℝ)+1)) ≤ d i := by
  rw [commonRate,div_mul_cancel₀ _ (by positivity)]
  exact inf'_le _ (mem_univ _)

theorem common_le (d : I → ℝ) (hd : ∀ i, 0 < d i) (i : I) : commonRate d ≤ d i := by
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  exact (le_mul_of_one_le_right (common_pos d hd).le (by nlinarith)).trans (common_mul d i)

end
end
end PolynomialVisits.Blocks
