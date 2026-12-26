module

public import PolynomialVisits.StartStein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy–Schwarz for masses supported on the count lattice -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t : ι → ℝ≥0} {g : (ι → ℤ) → ℂ} {A : ℝ}

theorem lattice_variation (ht : ∀ i, 0 < (t i:ℝ))
    (hz : ∀ x ∉ Set.range asInt, g x = 0)
    (he : ∀ T, errorSq T (poissonWeight t) (g ∘ asInt) ≤ A) :
    Variation g (√A) := by
  let f := g ∘ asInt
  have hp := poissonWeight_pos ht
  have hA : 0 ≤ A := by simpa [errorSq] using he ∅
  have h (T : Finset (ι → ℕ)) : ∑ x ∈ T, ‖f x‖ ≤ √A := by
    have hh := sum_mul_sq_le_sq_mul_sq T
      (fun x ↦ √(‖f x‖^2 / poissonWeight t x)) (fun x ↦ √(poissonWeight t x))
    have hm (x) : √(‖f x‖^2 / poissonWeight t x) * √(poissonWeight t x) = ‖f x‖ := by
      rw [sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _), div_mul_cancel₀ _ (sqrt_pos.2 (hp x)).ne']
    simp only [hm, sq_sqrt (hp _).le, sq_sqrt (div_nonneg (sq_nonneg _) (hp _).le)] at hh
    refine (le_sqrt (sum_nonneg fun _ _ ↦ norm_nonneg _) hA).mpr (hh.trans ?_)
    have ht' := (poissonWeight_hasSum t).summable.sum_le_tsum T (fun x _ ↦ (hp x).le)
    rw [(poissonWeight_hasSum t).tsum_eq] at ht'
    exact (mul_le_mul (he T) ht' (sum_nonneg fun x _ ↦ (hp x).le) hA).trans_eq (mul_one _)
  have hs : Variation f (√A) := h
  have hh : HasSum (fun x ↦ ‖g x‖) (∑' x, ‖f x‖) := by
    apply (asInt_injective.hasSum_iff (fun x hx ↦ ?_)).mp
    · exact hs.summable.norm.hasSum
    · simp [hz x hx]
  exact fun T ↦ (hh.summable.sum_le_tsum T (fun _ _ ↦ norm_nonneg _)).trans
    (hh.tsum_eq.le.trans hs.bound)

theorem qC_outside (t : ι → ℝ≥0) (x : ι → ℤ) (hx : x ∉ Set.range asInt) : qC t x = 0 := by
  simp [qC,qMass,extendCounts,show ¬ ∀ i, 0 ≤ x i from fun h ↦ hx (asInt_range x h)]

end
end
end PolynomialVisits
