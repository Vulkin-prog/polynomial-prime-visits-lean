module

public import PolynomialVisits.Increments
import Mathlib.Tactic.Linarith

/-! # A concrete model for all window lengths

At each time one independent Poisson increment of rate `b a` is added
to coordinate `a`. This supplies both hypotheses of the §6 estimates.
-/

namespace PolynomialVisits
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

@[expose] public section
noncomputable section

def earlierSteps (M j : ℕ) := univ.filter (fun k : Fin M ↦ k.val < j)

theorem earlierSteps_card {M j : ℕ} (hj : j ≤ M) : (earlierSteps M j).card = j := by
  conv => rhs; rw [← card_range j]
  refine card_bij (fun k _ ↦ k.val) ?_ (fun _ _ _ _ he ↦ Fin.ext he) ?_
  · intro k hk
    exact mem_range.mpr (mem_filter.mp hk).2
  · intro k hk
    exact ⟨⟨k, (mem_range.mp hk).trans_le hj⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩

theorem linear_model {ι : Type*} [Fintype ι] (b : ι → ℝ≥0) (hb : ∀ a, 1 ≤ (b a : ℝ))
    (M : ℕ) :
    Counts (Measure.pi (fun a ↦ Measure.pi (fun _ : Fin M ↦ poissonMeasure (b a))))
      (fun a j ↦ b a * j)
      (fun a j ↦ ∑ k ∈ earlierSteps M j, (fun ω : ι → Fin M → ℕ ↦ ω a k)) 1 M ∧
    Rates (fun a j ↦ ((b a * j : ℝ≥0) : ℝ)) 1 M 1 := by
  have hm : Monotone (earlierSteps M) := by
    intro i j hij k hk
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans_le hij⟩
  have he := product_counts (fun a (_ : Fin M) ↦ b a) (earlierSteps M) hm 1 M
  refine ⟨⟨?_, he.inc, he.coords⟩, ?_⟩
  · intro a i hi
    have hh := he.law a i hi
    rw [sum_const, nsmul_eq_mul, earlierSteps_card (mem_Icc.mp hi).2, mul_comm] at hh
    exact hh
  · simp only [NNReal.coe_mul, NNReal.coe_natCast]
    refine Rates.of_affine (fun a ↦ (b a : ℝ)) hb (E := 0) le_rfl (by norm_num) le_rfl ?_ ?_ ?_
    · intro a i hi
      have hp : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
      exact mul_pos (lt_of_lt_of_le zero_lt_one (hb a)) hp
    · intro a i j _ hij _
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (b a).coe_nonneg
    · intros
      simp

end
end
end PolynomialVisits
