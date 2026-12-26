module

public import PolynomialVisits.CharlierKernel
public import PolynomialVisits.Bessel
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity

/-! # The entire Schur and duality argument in the Charlier estimate

A Gram bound by the exact Charlier correlations suffices. The sum over
all multi-indices is proved to converge, including when some weights vanish.
-/

namespace PolynomialVisits
open Finset
open scoped InnerProductSpace

@[expose] public section
noncomputable section

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
  {t : ι → ℕ → ℝ} {L M h : ℕ} {v : ℕ → (ι → ℕ) → E}

/-- The hypotheses here follow from the joint identity (chcorr).
Writing them as inequalities also covers orthogonal projections that
preserve the two bounds. -/
structure CharlierGram (t : ι → ℕ → ℝ) (L M : ℕ) (v : ℕ → (ι → ℕ) → E) : Prop where
  same : ∀ i ∈ Icc L M, ∀ j ∈ Icc L M, ∀ α, ‖⟪v i α, v j α⟫_ℂ‖ ≤ corr t α i j
  other : ∀ i ∈ Icc L M, ∀ j ∈ Icc L M, ∀ α β, α ≠ β → ⟪v i α, v j β⟫_ℂ = 0

variable (ht : Rates t L M h) (hg : CharlierGram t L M v) (x : E)
include ht hg

/-- Finite expansion of arbitrary shape. -/
theorem chaos_finite (s : Finset (ι → ℕ)) :
    ∑ i ∈ Icc L M, ∑ α ∈ s, chaosWeight α i * ‖⟪v i α, x⟫_ℂ‖ ^ 2 ≤
      8 * h * ‖x‖ ^ 2 := by
  classical
  let T := Icc L M ×ˢ s
  let w (a : ℕ × (ι → ℕ)) := chaosWeight a.2 a.1
  let u (a : ℕ × (ι → ℕ)) := v a.1 a.2
  have hr : ∀ a ∈ T, ∑ b ∈ T, w b * ‖⟪u a, u b⟫_ℂ‖ ≤ 8 * h := by
    rintro ⟨i, α⟩ ha
    obtain ⟨hi, hα⟩ := mem_product.mp ha
    unfold T
    rw [sum_product]
    refine le_trans (sum_le_sum fun j hj ↦ ?_) (corr_row α ht hi)
    change ∑ β ∈ s, chaosWeight β j * ‖⟪v i α, v j β⟫_ℂ‖ ≤ _
    rw [sum_eq_single_of_mem α hα]
    · exact mul_le_mul_of_nonneg_left (hg.same i hi j hj α) (chaosWeight_nonneg _ _)
    · intro β _ hβ
      rw [hg.other i hi j hj α β (Ne.symm hβ), norm_zero, mul_zero]
  have hw : ∀ a ∈ T, 0 ≤ w a := fun _ _ ↦ chaosWeight_nonneg _ _
  simpa only [T, sum_product, w, u] using weighted_bessel hw (by positivity) hr x

theorem chaos_summable {i : ℕ} (hi : i ∈ Icc L M) :
    Summable fun α ↦ chaosWeight α i * ‖⟪v i α, x⟫_ℂ‖ ^ 2 := by
  refine summable_of_sum_le (c := 8 * h * ‖x‖ ^ 2)
    (fun α ↦ mul_nonneg (chaosWeight_nonneg _ _) (sq_nonneg _)) fun s ↦ ?_
  refine le_trans ?_ (chaos_finite ht hg x s)
  exact single_le_sum (f := fun j ↦ ∑ α ∈ s, chaosWeight α j * ‖⟪v j α, x⟫_ℂ‖ ^ 2)
    (fun j _ ↦ sum_nonneg fun α _ ↦ mul_nonneg (chaosWeight_nonneg α j) (sq_nonneg _)) hi

/-- The constant term automatically has zero weight. -/
theorem chaos_of_gram :
    ∑ i ∈ Icc L M, ∑' α, chaosWeight α i * ‖⟪v i α, x⟫_ℂ‖ ^ 2 ≤
      8 * h * ‖x‖ ^ 2 := by
  rw [← Summable.tsum_finsetSum (f := fun i α ↦ chaosWeight α i * ‖⟪v i α, x⟫_ℂ‖ ^ 2)
    (fun _ hi ↦ chaos_summable ht hg x hi)]
  refine Real.tsum_le_of_sum_le (fun _ ↦ sum_nonneg fun _ _ ↦
    mul_nonneg (chaosWeight_nonneg _ _) (sq_nonneg _)) fun s ↦ ?_
  rw [sum_comm]
  exact chaos_finite ht hg x s

end
end
end PolynomialVisits
