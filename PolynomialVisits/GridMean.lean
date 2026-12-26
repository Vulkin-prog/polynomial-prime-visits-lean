module

public import PolynomialVisits.Cells
public import PolynomialVisits.Raising
import Mathlib.Tactic.Positivity

/-! # Moments under products of possibly degenerate Poisson distributions -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t u : ι → ℝ≥0} {f g : (ι → ℕ) → ℝ} {a b : ℝ}

/-- Expected values, as unconditionally convergent sums over cells. -/
def GridMean (t : ι → ℝ≥0) (f : (ι → ℕ) → ℝ) (a : ℝ) :=
  HasSum (fun x ↦ poissonWeight t x * f x) a

theorem poissonWeight_nonneg (t : ι → ℝ≥0) (x : ι → ℕ) : 0 ≤ poissonWeight t x := by
  rw [← weight_pi]
  exact measureReal_nonneg

theorem poissonWeight_hasSum (t : ι → ℝ≥0) : HasSum (poissonWeight t) 1 := by
  have hh := HasMean.discrete.mp
    (HasMean.one (μ := Measure.pi (fun i ↦ ProbabilityTheory.poissonMeasure (t i))))
  exact hh.congr_fun fun x ↦ by simp [weight_pi]

namespace GridMean

theorem const (t : ι → ℝ≥0) (a : ℝ) : GridMean t (fun _ ↦ a) a := by
  simpa only [GridMean, one_mul] using (poissonWeight_hasSum t).mul_right a

theorem add (hf : GridMean t f a) (hg : GridMean t g b) :
    GridMean t (fun x ↦ f x + g x) (a+b) :=
  (HasSum.add hf hg).congr_fun fun _ ↦ mul_add _ _ _

theorem sub (hf : GridMean t f a) (hg : GridMean t g b) :
    GridMean t (fun x ↦ f x - g x) (a-b) :=
  (HasSum.sub hf hg).congr_fun fun _ ↦ mul_sub _ _ _

theorem mul (c : ℝ) (hf : GridMean t f a) : GridMean t (fun x ↦ c * f x) (c*a) :=
  (HasSum.mul_left c hf).congr_fun fun _ ↦ mul_left_comm _ _ _

theorem congr (hf : GridMean t f a) (he : ∀ x, g x = f x) (h : b = a) : GridMean t g b := by
  rw [funext he, h]
  exact hf

theorem sum {κ : Type*} {s : Finset κ} {F : κ → (ι → ℕ) → ℝ} {v : κ → ℝ}
    (h : ∀ i ∈ s, GridMean t (F i) (v i)) :
    GridMean t (fun x ↦ ∑ i ∈ s, F i x) (∑ i ∈ s, v i) :=
  (hasSum_sum (f := fun i x ↦ poissonWeight t x * F i x) h).congr_fun fun _ ↦ mul_sum _ _ _

omit [Fintype ι] in
theorem bump_range [DecidableEq ι] (i : ι) (x : ι → ℕ) (h : x ∉ Set.range (bump i)) :
    x i = 0 := by
  by_contra ht
  apply h
  refine ⟨x - Pi.single i 1, ?_⟩
  ext j
  by_cases hji : j = i
  · subst j
    simp
    omega
  · simp [bump_other hji,hji]

/-- Summation by parts on the counting lattice, valid also at zero intensity. -/
theorem size_bias [DecidableEq ι] (i : ι) (hf : GridMean t (fun x ↦ f (bump i x)) a) :
    GridMean t (fun x ↦ x i * f x) ((t i:ℝ) * a) := by
  unfold GridMean
  apply ((bump_injective i).hasSum_iff ?_).mp
  · refine (HasSum.mul_left (t i:ℝ) hf).congr_fun fun x ↦ ?_
    simp only [Function.comp_apply, bump_same, Nat.cast_add, Nat.cast_one, ← mul_assoc, weight_bump]
  · intro x hx
    simp [bump_range i x hx]

theorem coord (t : ι → ℝ≥0) (i : ι) : GridMean t (fun x ↦ x i) (t i) := by
  classical
  simpa using size_bias (f := fun _ ↦ 1) i (const t 1)

end GridMean

end
end
end PolynomialVisits
