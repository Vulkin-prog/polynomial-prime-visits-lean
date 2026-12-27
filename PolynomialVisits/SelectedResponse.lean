module

public import PolynomialVisits.FixedResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy inequalities for a shift selected after seeing the whole path -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

def cost (μ : Measure Ω) (T : ℝ) (f : Ω → ℝ) :=
  √T * (∫ z, f z ^ 2 ∂μ)

def selected (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (W : Ω → ℤ) (d : ℕ → ℝ) (n : ℕ) (z : Ω) :=
  response X k (W z) d n z

variable {W : Ω → ℤ} {d : ℕ → ℝ} {f g h : Ω → ℝ}

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem selected_le (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (W : Ω → ℤ)
    (d : ℕ → ℝ) (n : ℕ) (z : Ω) :
    |selected X k W d n z| ≤ ∑ i ∈ range n, |d i| := by
  unfold selected response
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact sum_le_sum fun i _ ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (diff_bound ..)

theorem selected_sq (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (W : Ω → ℤ)
    (d : ℕ → ℝ) (n : ℕ) : Integrable (fun z ↦ selected X k W d n z ^ 2) μ :=
  bounded (a := (∑ i ∈ range n, |d i|)^2) fun z ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (selected_le ..) _

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem cost_union (hf : Integrable (fun z ↦ f z ^ 2) μ)
    (hg : Integrable (fun z ↦ g z ^ 2) μ) (hh : Integrable (fun z ↦ h z ^ 2) μ)
    (he : ∀ z, f z ^ 2 ≤ g z ^ 2 + h z ^ 2) :
    cost μ T f ≤ cost μ T g + cost μ T h := by
  have ha := integral_mono hf (hg.add hh) he
  simp only [Pi.add_apply,integral_add hg hh] at ha
  unfold cost
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left ha (sqrt_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem cost_choice {E : Ω → Prop} [DecidablePred E]
    (hg : Integrable (fun z ↦ g z ^ 2) μ) (hh : Integrable (fun z ↦ h z ^ 2) μ) :
    cost μ T (fun z ↦ if E z then g z else h z) ≤ cost μ T g + cost μ T h := by
  have he (z) : (if E z then g z else h z)^2 ≤ g z^2 + h z^2 := by
    split <;> linarith [sq_nonneg (g z),sq_nonneg (h z)]
  refine cost_union ?_ hg hh he
  exact Integrable.mono' (hg.add hh) Measurable.of_discrete.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he z)

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem cost_add (hf : Integrable (fun z ↦ f z ^ 2) μ)
    (hg : Integrable (fun z ↦ g z ^ 2) μ) (hh : Integrable (fun z ↦ h z ^ 2) μ)
    (he : ∀ z, f z = g z + h z)  :
    A * cost μ T f ≤ (A+1) * (A * cost μ T g + cost μ T h) := by
  have hp (z) : A * f z^2 ≤ (A+1)*(A*g z^2 + h z^2) := by
    rw [he]; nlinarith [sq_nonneg (A*g z-h z)]
  have hu := integral_mono (hf.const_mul A) (((hg.const_mul A).add hh).const_mul (A+1)) hp
  simp only [Pi.add_apply,integral_const_mul,integral_add (hg.const_mul A) hh] at hu
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hu (sqrt_nonneg T)]

end Short

end
end
end PolynomialVisits
