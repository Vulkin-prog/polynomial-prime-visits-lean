module

public import PolynomialVisits.Raising
public import PolynomialVisits.RelativeError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The degree split at the observation time in Lemma 6.2 -/

namespace PolynomialVisits
open Real Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] {t : ι → ℝ≥0}
  {j : ℕ} {B : ℝ} {a : ι} {c : (ι → ℕ) → ℂ}
  {s : Finset (ι → ℕ)} {T : Finset κ} {x : κ → ι → ℕ}

def energy (j : ℕ) (c : (ι → ℕ) → ℂ) (s : Finset (ι → ℕ)) :=
  ∑ α ∈ s, chaosWeight α j * ‖c α‖ ^ 2

theorem energy_nonneg (j : ℕ) (c : (ι → ℕ) → ℂ) (s : Finset (ι → ℕ)) : 0 ≤ energy j c s :=
  sum_nonneg fun _ _ ↦ mul_nonneg (chaosWeight_nonneg _ _) (sq_nonneg _)

theorem energy_mono {u : Finset (ι → ℕ)} (hu : u ⊆ s) :
    energy j c u ≤ energy j c s :=
  sum_le_sum_of_subset_of_nonneg hu fun _ _ _ ↦ mul_nonneg (chaosWeight_nonneg _ _) (sq_nonneg _)

theorem SynthesisBound.reindex (hb : SynthesisBound t) (hx : Set.InjOn x ↑T)
    {p : (ι → ℕ) → (ι → ℕ)} (hp : Function.Injective p)
    (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) :
    errorSq T (fun u ↦ poissonWeight t (x u))
      (fun u ↦ ∑ α ∈ s, c α * weightedPoly t (p α) (x u)) ≤ ∑ α ∈ s, ‖c α‖ ^ 2 := by
  classical
  have hh := hb p hp s (T.image x) c
  rw [sum_image hx] at hh
  exact hh

/-- On the nonconstant lower degrees the raising factor is controlled by
the degree weight whenever `j ≤ B * t a`. -/
theorem low_factor (hj : 0 < (j : ℝ)) (ht : 0 < (t a : ℝ))
    (hjB : (j : ℝ) ≤ B * (t a : ℝ)) (hc : c 0 = 0)
    (α : ι → ℕ) (hα : ∑ b, α b ≤ j) :
    ‖c α * (raiseFactor t a α : ℂ)‖ ^ 2 ≤ 2 * B * (chaosWeight α j * ‖c α‖ ^ 2) := by
  by_cases ha : α = 0
  · simp [ha, hc]
  have hk : 1 ≤ ∑ b, α b := by
    obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
    have h1 : α b ≠ 0 := hb
    exact (Nat.one_le_iff_ne_zero.mpr h1).trans (single_le_sum (f := α)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ b))
  have hk' : α a ≤ ∑ b, α b := single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
  have he : (α a : ℝ) + 1 ≤ 2 * ((∑ b, α b : ℕ) : ℝ) := by
    exact_mod_cast (show α a + 1 ≤ 2 * ∑ b, α b by omega)
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, raiseFactor,
    sq_sqrt (by positivity), chaosWeight, min_eq_right ((div_le_one hj).mpr (by exact_mod_cast hα)),
    ← mul_assoc, mul_comm (‖c α‖ ^ 2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← mul_div_assoc, div_le_div_iff₀ ht hj]
  refine (mul_le_mul he hjB hj.le (by positivity)).trans_eq (by ring)

theorem high_expansion (hb : SynthesisBound t) (hx : Set.InjOn x ↑T) (hj : 0 < (j : ℝ))
    (hs : ∀ α ∈ s, j < ∑ b, α b) (c : (ι → ℕ) → ℂ) :
    errorSq T (fun u ↦ poissonWeight t (x u)) (fun u ↦ synthesis t c s (x u)) ≤
      energy j c s := by
  refine (hb.reindex hx Function.injective_id s c).trans_eq ?_
  refine sum_congr rfl fun α hα ↦ ?_
  have hle : (j : ℝ) ≤ ((∑ b, α b : ℕ) : ℝ) := by exact_mod_cast (hs α hα).le
  rw [chaosWeight, min_eq_left ((one_le_div hj).mpr hle), one_mul]

variable [DecidableEq ι]

theorem low_difference (hb : SynthesisBound t) (hx : Set.InjOn x ↑T) {y : κ → ι → ℕ}
    (hy : ∀ u ∈ T, x u = bump a (y u))
    (hj : 0 < (j : ℝ)) (ht : 0 < (t a : ℝ))
    (hjB : (j : ℝ) ≤ B * (t a : ℝ)) (hc : c 0 = 0) (hs : ∀ α ∈ s, ∑ b, α b ≤ j) :
    errorSq T (fun u ↦ poissonWeight t (x u))
      (fun u ↦ synthesis t c s (y u) - synthesis t c s (x u)) ≤ 2 * B * energy j c s := by
  have hh := hb.reindex hx (bump_injective a) s (fun α ↦ c α * (raiseFactor t a α : ℂ))
  refine le_trans (le_of_eq ?_) (le_trans hh ?_)
  · refine errorSq_congr fun u hu ↦ ?_
    rw [hy u hu, synthesis_bump a ht]
  · rw [energy, mul_sum]
    exact sum_le_sum fun α hα ↦ low_factor hj ht hjB hc α (hs α hα)

end
end
end PolynomialVisits
