module

public import PolynomialVisits.VisitWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The factorial identity and the repeated-time bound for several targets -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {Ω ι E : Type*} [Fintype ι] {Y : ℕ → Ω → E}
    {q T : ℕ} {t g : Fin q → ℕ} {k : ι → ℕ → E} {w : ι → ℕ → ℝ} {H : ℝ}
variable [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem combined_measurable (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (k : ι → ℕ → E)
    (w : ι → ℕ → ℝ) : Measurable (combined Y k w T) :=
  Finset.measurable_fun_sum _ fun a _ ↦ countAt_measurable hy (k a) (w a)

theorem combined_integrable (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (k : ι → ℕ → E)
    (w : ι → ℕ → ℝ) (q : ℕ) : Integrable (fun ω ↦ combined Y k w T ω ^ q) μ :=
  Integrable.of_bound ((combined_measurable hy k w).pow_const q).aestronglyMeasurable
    ((∑ a, ∑ j ∈ Icc 1 T, ‖w a j‖)^q) (Eventually.of_forall fun ω ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sum_le ..).trans (sum_le_sum fun _ _ ↦ countAt_norm ..)) q)

omit [Fintype ι] in
theorem entry_integrable (hy : ∀ j ∈ Icc 1 T, Measurable (Y j))
    (k : ι → ℕ → E) (w : ι → ℕ → ℝ) (b : Fin q → ι) (hg : g ∈ simplex q T) :
    Integrable (entry Y k w b (arrival g)) μ :=
  Integrable.const_mul ((integrable_const (1:ℝ)).indicator
    (joint_set hy (arrival_mem hg) (fun i ↦ k (b i) (arrival g i)))) _

theorem spaced_integrable (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (k : ι → ℕ → E)
    (w : ι → ℕ → ℝ) (q : ℕ) : Integrable (spaced Y k w q T) μ := by
  rw [funext (spaced_expand Y k w q T)]
  exact Integrable.const_mul (integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun _ hg ↦ entry_integrable hy k w b hg) _

variable [AddCommGroup E]

def stepWord (μ : Measure Ω) (Y : ℕ → Ω → E) (k : ι → ℕ → E) (w : ι → ℕ → ℝ)
    (b : Fin q → ι) (g : Fin q → ℕ) (i : Fin q) :=
  let j := arrival g i
  let l := prior (arrival g) i
  w (b i) j * stepChance μ Y l j (k (b i) j - startAt (k (previous b i)) l)

def wordDiagram (μ : Measure Ω) (Y : ℕ → Ω → E) (k : ι → ℕ → E) (w : ι → ℕ → ℝ)
    (q T : ℕ) :=
  ∑ b : Fin q → ι, ∑ g ∈ simplex q T, ∏ i, stepWord μ Y k w b g i

theorem word_factorial (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (W : Walk μ T Y)
    (k : ι → ℕ → E) (w : ι → ℕ → ℝ) (q : ℕ) :
    (∫ ω, spaced Y k w q T ω ∂μ) = (q.factorial:ℝ) * wordDiagram μ Y k w q T := by
  simp_rw [spaced_expand]
  rw [integral_const_mul,integral_finsetSum]
  · congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ (fun g hg ↦ entry_integrable hy k w b hg)]
    refine sum_congr rfl fun g hg ↦ ?_
    have ht := arrival_mem hg
    simp only [entry,wordEvent]
    rw [integral_const_mul,integral_indicator_one (joint_set hy ht (fun i ↦ k (b i) (arrival g i))),
      W.factor ht (fun i ↦ k (b i) (arrival g i)),← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [prior_word ht k b i]
    rfl
  · intro b _
    exact integrable_finsetSum _ fun _ hg ↦ entry_integrable hy k w b hg

theorem word_error (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (W : Walk μ T Y)
    (k : ι → ℕ → E) (hw : ∀ a, ∀ j ∈ Icc 1 T, 0 ≤ w a j ∧ w a j ≤ H)
    (hh : 0 ≤ H) (q : ℕ) :
    let a := (∫ ω, combined Y k w T ω^(q+1) ∂μ) -
      ((q+1).factorial:ℝ) * wordDiagram μ Y k w (q+1) T
    0 ≤ a ∧ a ≤ (q:ℝ) * (q+1) / 2 * (Fintype.card ι * H) *
      (∫ ω, combined Y k w T ω^q ∂μ) := by
  dsimp only
  rw [← word_factorial hy W,← integral_sub (combined_integrable hy k w _)
    (spaced_integrable hy k w _)]
  have hp (ω : Ω) (j : ℕ) (hj : j ∈ Icc 1 T) := (weightAt_bounds Y k hw ω hj).1
  have hc (ω : Ω) (j : ℕ) (hj : j ∈ Icc 1 T) := (weightAt_bounds Y k hw ω hj).2
  refine ⟨integral_nonneg (fun ω ↦ sub_nonneg.mpr (by
    rw [combined_eq]; exact distinct_le_pow _ (hp ω) (hc ω))),?_⟩
  rw [← integral_const_mul]
  refine integral_mono ((combined_integrable hy k w _).sub (spaced_integrable hy k w _))
    ((combined_integrable hy k w _).const_mul _) fun ω ↦ ?_
  rw [combined_eq]
  exact repeated_le _ (hp ω) (hc ω) (by positivity)

end Occupation

end
end
end PolynomialVisits
