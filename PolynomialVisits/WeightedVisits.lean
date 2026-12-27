module

public import PolynomialVisits.StepGaussian
public import PolynomialVisits.OrderedProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted occupation counts and their factorial moments -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {q T : ℕ} {t g : Fin q → ℕ} {Y : ℕ → Ω → E}
    {k : ℕ → E} {w : ℕ → ℝ} {K R : ℝ} {d : ℕ}

def point {Ω E : Type*} (Y : ℕ → Ω → E) (k : ℕ → E) (j : ℕ) (ω : Ω) : ℝ :=
  if Y j ω = k j then 1 else 0

def countAt {Ω E : Type*} (Y : ℕ → Ω → E) (k : ℕ → E) (w : ℕ → ℝ) (T : ℕ) (ω : Ω) :=
  ∑ j ∈ Icc 1 T, w j * point Y k j ω

def allDistinct {Ω E : Type*} (Y : ℕ → Ω → E) (k : ℕ → E) (w : ℕ → ℝ)
    (q T : ℕ) (ω : Ω) :=
  distinctTotal (Icc 1 T) q (fun j ↦ w j * point Y k j ω)

section
omit [MeasurableSpace Ω] [AddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem point_nonneg (Y : ℕ → Ω → E) (k : ℕ → E) (j : ℕ) (ω : Ω) :
    0 ≤ point Y k j ω := by unfold point; split <;> simp

theorem point_le (Y : ℕ → Ω → E) (k : ℕ → E) (j : ℕ) (ω : Ω) :
    point Y k j ω ≤ 1 := by unfold point; split <;> simp

theorem point_prod (Y : ℕ → Ω → E) (k : ℕ → E) (t : Fin q → ℕ) (ω : Ω) :
    (∏ i, point Y k (t i) ω) =
      {z | ∀ i, Y (t i) z = k (t i)}.indicator (1 : Ω → ℝ) ω := by
  simp [point,prod_boole,Set.indicator]

theorem countAt_nonneg (Y : ℕ → Ω → E) (k : ℕ → E)
    (hw : ∀ j ∈ Icc 1 T, 0 ≤ w j) (ω : Ω) : 0 ≤ countAt Y k w T ω :=
  sum_nonneg fun j hj ↦ mul_nonneg (hw j hj) (point_nonneg ..)

theorem countAt_norm (Y : ℕ → Ω → E) (k : ℕ → E) (w : ℕ → ℝ) (T : ℕ) (ω : Ω) :
    ‖countAt Y k w T ω‖ ≤ ∑ j ∈ Icc 1 T, ‖w j‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul,Real.norm_of_nonneg (point_nonneg ..)]
  exact mul_le_of_le_one_right (norm_nonneg _) (point_le ..)

theorem allDistinct_eq (Y : ℕ → Ω → E) (k : ℕ → E) (w : ℕ → ℝ) (q T : ℕ) (ω : Ω) :
    allDistinct Y k w q T ω = (q.factorial:ℝ) * ∑ t ∈ ordered q T,
      (∏ i, w (t i)) * {z | ∀ i, Y (t i) z = k (t i)}.indicator (1 : Ω → ℝ) ω := by
  simp only [allDistinct,distinctTotal,distinct_ordered,prod_mul_distrib,point_prod]

end

omit [AddCommGroup E] in
theorem point_measurable {j : ℕ} (hj : Measurable (Y j)) (k : ℕ → E) :
    Measurable (point Y k j) :=
  Measurable.ite (hj (measurableSet_singleton (k j))) measurable_const measurable_const

omit [AddCommGroup E] in
theorem countAt_measurable (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (k : ℕ → E)
    (w : ℕ → ℝ) : Measurable (countAt Y k w T) :=
  Finset.measurable_fun_sum _ fun j hj ↦ measurable_const.mul (point_measurable (hy j hj) k)

variable [IsProbabilityMeasure μ]

omit [AddCommGroup E] in
theorem countAt_integrable (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (k : ℕ → E)
    (w : ℕ → ℝ) (q : ℕ) : Integrable (fun ω ↦ countAt Y k w T ω ^ q) μ :=
  Integrable.of_bound ((countAt_measurable hy k w).pow_const q).aestronglyMeasurable
    ((∑ j ∈ Icc 1 T, ‖w j‖)^q) (Eventually.of_forall fun ω ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (countAt_norm ..) q)

omit [AddCommGroup E] in
theorem joint_set (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (ht : t ∈ ordered q T)
    (x : Fin q → E) : MeasurableSet {z | ∀ i, Y (t i) z = x i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    hy _ (mem_Icc.mpr ((mem_ordered.mp ht).1 i)) (measurableSet_singleton (x i))

omit [AddCommGroup E] in
theorem distinct_integrable (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (k : ℕ → E)
    (w : ℕ → ℝ) (q : ℕ) : Integrable (allDistinct Y k w q T) μ := by
  simp_rw [funext (allDistinct_eq Y k w q T)]
  exact Integrable.const_mul (integrable_finsetSum _ fun t ht ↦
    Integrable.const_mul ((integrable_const (1:ℝ)).indicator
      (joint_set hy ht (k ∘ t))) _) _

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem prior_level (ht : t ∈ ordered q T) (k : ℕ → E) (i : Fin q) :
    prior (k ∘ t) i = startAt k (prior t i) := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    induction i using Fin.cases with
    | zero => simp [startAt]
    | succ i =>
      rw [prior_succ,prior_succ,startAt_pos _ ((mem_ordered.mp ht).1 i.castSucc).1]
      rfl

def factorAt (μ : Measure Ω) (Y : ℕ → Ω → E) (k : ℕ → E) (w : ℕ → ℝ) (i j : ℕ) :=
  w j * stepChance μ Y i j (k j - startAt k i)

def diagram (μ : Measure Ω) (Y : ℕ → Ω → E) (k : ℕ → E) (w : ℕ → ℝ)
    (q T : ℕ) :=
  ∑ g ∈ simplex q T, ∏ i, factorAt μ Y k w (prior (arrival g) i) (arrival g i)

theorem factorial_moment (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (W : Walk μ T Y)
    (k : ℕ → E) (w : ℕ → ℝ) (q : ℕ) :
    (∫ ω, allDistinct Y k w q T ω ∂μ) = (q.factorial:ℝ) * diagram μ Y k w q T := by
  simp_rw [allDistinct_eq]
  rw [integral_const_mul,integral_finsetSum]
  · congr 1
    rw [ordered_as_gaps,diagram]
    refine sum_congr rfl fun g hg ↦ ?_
    have ht := arrival_mem hg
    rw [integral_const_mul,integral_indicator_one (joint_set hy ht (fun i ↦ k (arrival g i))),
      W.factor ht (fun i ↦ k (arrival g i)),← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have he := prior_level ht k i
    simp only [Function.comp_def] at he
    rw [he]
    rfl
  · intro t ht
    exact Integrable.const_mul ((integrable_const (1:ℝ)).indicator
      (joint_set hy ht (k ∘ t))) _

theorem factorial_error (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (W : Walk μ T Y)
    (k : ℕ → E) (hw : ∀ j ∈ Icc 1 T, 0 ≤ w j) (hb : ∀ j ∈ Icc 1 T, w j ≤ R)
    (hR : 0 ≤ R) (q : ℕ) :
    let a := (∫ ω, countAt Y k w T ω^(q+1) ∂μ) -
      ((q+1).factorial:ℝ) * diagram μ Y k w (q+1) T
    0 ≤ a ∧ a ≤ (q:ℝ) * (q+1) / 2 * R * (∫ ω, countAt Y k w T ω^q ∂μ) := by
  dsimp only
  rw [← factorial_moment hy W,← integral_sub (countAt_integrable hy k w _)
    (distinct_integrable hy k w _)]
  have hp (ω : Ω) (j : ℕ) (hj : j ∈ Icc 1 T) : 0 ≤ w j * point Y k j ω :=
    mul_nonneg (hw j hj) (point_nonneg ..)
  have hc (ω : Ω) (j : ℕ) (hj : j ∈ Icc 1 T) : w j * point Y k j ω ≤ R :=
    (mul_le_of_le_one_right (hw j hj) (point_le ..)).trans (hb j hj)
  refine ⟨integral_nonneg (fun ω ↦ sub_nonneg.mpr (distinct_le_pow _ (hp ω) (hc ω))),?_⟩
  rw [← integral_const_mul]
  exact integral_mono ((countAt_integrable hy k w _).sub (distinct_integrable hy k w _))
    ((countAt_integrable hy k w _).const_mul _) fun ω ↦ repeated_le _ (hp ω) (hc ω) hR

end Occupation

end
end
end PolynomialVisits
