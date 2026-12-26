module

public import PolynomialVisits.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lemma 6.2 in the central box

The loss per lattice step is 8. The constant multiplying the exponential
depends only on the chosen radius parameter and growth stride.
-/

namespace PolynomialVisits
open MeasureTheory Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ}
  {L M h : ℕ} {F : Ω → ℂ} {δ : ℝ}

/-- The sum in (centdiff) at a single observation time. -/
def translatedError (t : ι → ℝ≥0) (R : ℝ) (f : (ι → ℕ) → ℂ) (w : ι → ℤ) :=
  ∑ x ∈ box t R, ‖extendCounts f (x-w) - extendCounts f x‖ ^ 2 /
    extendCounts (poissonWeight t) x

theorem translatedError_eq {t : ι → ℝ≥0} {R : ℝ} {w : ι → ℤ} (f : (ι → ℕ) → ℂ)
    (hw : (length₁ w : ℝ) ≤ R) (ht : ∀ a, 4 * R ≤ (t a : ℝ)) :
    translatedError t R f w =
      errorSq (box t R) (fun u ↦ poissonWeight t (countsOf u))
        (fun u ↦ f (countsOf (u-w)) - f (countsOf u)) := by
  refine sum_congr rfl fun x hx ↦ ?_
  have h1 := (box_band ((Nat.cast_nonneg _).trans hw) ht hx).1
  have h2 := (shifted_band hw ht hx).1
  rw [extendCounts_eq _ h2, extendCounts_eq _ h1, extendCounts_eq _ h1]

/-- Lemma 6.2 with a concrete constant. The smallness condition
`4 δ j ≤ τᵢⱼ` ensures positive counts and comparable masses throughout
the paths used in the proof. -/
theorem Counts.first_differences (hn : Counts μ r N L M)
    (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h) (hF : MemLp F 2 μ)
    (hδ : 0 < δ) (hsmall : ∀ j ∈ Icc L M, ∀ b, 4 * (δ * j) ≤ (r b j : ℝ))
    (w : ι → ℤ) :
    ∑ j ∈ (Icc L M).filter (fun j : ℕ ↦ (length₁ w : ℝ) ≤ δ * j),
      translatedError (fun a ↦ r a j) (δ * j) (centered μ N F j) w ≤
      8 ^ length₁ w * ((8 * (1 / (4 * δ)) + 24) * (8 * h * (∫ ω, ‖F ω‖ ^ 2 ∂μ))) := by
  let J := (Icc L M).filter (fun j : ℕ ↦ (length₁ w : ℝ) ≤ δ * j)
  have hJ : J ⊆ Icc L M := filter_subset _ _
  have hw (j : ℕ) (hj : j ∈ J) : (length₁ w : ℝ) ≤ δ * j := (mem_filter.mp hj).2
  have hu (j : ℕ) (hj : j ∈ J) (b : ι) : 4 * (δ * j) ≤ (r b j : ℝ) := hsmall j (hJ hj) b
  have hd (j : ℕ) (hj : j ∈ J) (b : ι) : (j : ℝ) ≤ 1 / (4 * δ) * (r b j : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith [hu j hj b]
  have hb := hn.centered_band ht hF (by positivity : 0 ≤ 1 / (4 * δ)) hJ hd
    (fun j ↦ box (fun a ↦ r a j) (δ * j)) countsOf (fun x ↦ countsOf (x-w))
    (fun j hj ↦ box_inj (by positivity) (hu j hj))
    (fun j hj _ hx ↦ (box_band (by positivity) (hu j hj) hx).2)
    (fun j hj _ hx ↦ (shifted_band (hw j hj) (hu j hj) hx).2)
    (fun j hj ↦ box_displacement (hw j hj) (hu j hj))
  rw [length₁_neg] at hb
  refine (le_of_eq ?_).trans hb
  exact sum_congr rfl fun j hj ↦ translatedError_eq _ (hw j hj) (hu j hj)

end
end
end PolynomialVisits
