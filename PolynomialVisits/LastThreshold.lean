module

public import PolynomialVisits.LastEntropy
public import PolynomialVisits.LinearModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A concrete counterexample at the final threshold -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LastBit
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Unit → ℕ → Ω → ℕ} {M j : ℕ} {r : Unit → ℝ≥0}

theorem parity_distance {p : (Unit → ℕ) → ℝ} (hp : MassOne p) (r : Unit → ℝ≥0)
    (he : ∀ x, 0 < p x → Even (x ())) :
    (1-exp (-2*r ()))/2 ≤ TV p (poissonWeight r) := by
  have hh : HasSum (fun x ↦ p x * (-1:ℝ)^(x ())) 1 := by
    refine hp.total.congr_fun fun x ↦ ?_
    rcases (hp.nonneg x).eq_or_lt with h|h
    · simp [←h]
    rw [(he x h).neg_one_pow,mul_one]
  have hs := (hp.total.summable.sub (poissonWeight_hasSum r).summable).abs
  refine div_le_div_of_nonneg_right (hasSum_le ?_ (hh.sub (signed_grid r)) hs.hasSum) (by norm_num)
  intro x
  rw [←sub_mul]
  exact (le_abs_self _).trans_eq (by simp [abs_mul])

abbrev World (M : ℕ) := Unit → Fin M → ℕ

noncomputable abbrev source (M : ℕ) : Measure (World M) :=
  Measure.pi (fun _ : Unit ↦ Measure.pi (fun _ : Fin M ↦ poissonMeasure 1))

def walk (M : ℕ) (i : Unit) (j : ℕ) :=
  ∑ k ∈ earlierSteps M j, (fun ω : World M ↦ ω i k)

theorem walk_law (M : ℕ) : Counts (source M) rate (walk M) 1 M := by
  unfold rate walk source World
  simpa only [one_mul] using
    (linear_model (fun _ : Unit ↦ 1) (by simp) M).1

def lastKL (M j : ℕ) :=
  relative (source M) (adjusted (walk M) M) (target (source M) (walk M) M) j

def lastTV (M j : ℕ) :=
  distance (source M) (adjusted (walk M) M) (target (source M) (walk M) M) j

/-- At every time a single common bit is added to the independent-increment
process. The final count is always even. The summed estimates hold uniformly
even though the final entropy and total variation stay bounded away from zero. -/
theorem final_threshold : ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
    (∀ j ω, walk M () j ω ≤ total (walk M) M j ω ∧
      total (walk M) M j ω ≤ walk M () j ω + 1) ∧
    (∀ ω, Even (total (walk M) M M ω)) ∧
    (∀ j ∈ Icc 1 M, FiniteKL (lawGrid (source M) (adjusted (walk M) M j))
      (poissonWeight (target (source M) (walk M) M j))) ∧
    ∑ j ∈ Icc 1 M, lastTV M j ^ 2 ≤ ∑ j ∈ Icc 1 M, lastKL M j ∧
    ∑ j ∈ Icc 1 M, lastKL M j ≤ C ∧
    log 2 - exp (-2*M) ≤ lastKL M M ∧ (1-exp (-2*M))/2 ≤ lastTV M M := by
  obtain ⟨K,hk⟩ := poisson_bounds (φ := projection) (fun x ↦ ⟨x,rfl⟩) 1 0
  refine ⟨budget K,fun M hM ↦ ?_⟩
  have hy (j : ℕ) : Measurable (walk M () j) :=
    by
      change Measurable (fun ω ↦ walk M () j ω)
      simp only [walk,Finset.sum_apply]
      exact Finset.measurable_fun_sum _ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_pi_apply ())
  have hn := walk_law M
  obtain ⟨hf,hs,hh,he⟩ := example_bound hk hM hn (fun j _ ↦ hy j)
  refine ⟨within_one _ _,even_end _ _,hf,hs,hh,he,?_⟩
  have hw := (adjusted_matched hn (mem_Icc.mpr ⟨hM,le_rfl⟩) (hy M) (hy M)).toMassOne
  refine le_trans ?_ (parity_distance hw (target (source M) (walk M) M M)
    (adjusted_even _ _ _))
  refine div_le_div_of_nonneg_right (sub_le_sub_left (exp_le_exp.mpr ?_) _) (by norm_num)
  rw [target_eq hn hM]
  linarith [(increment_bounds hn hM).1]

end LastBit

end
end
end PolynomialVisits
