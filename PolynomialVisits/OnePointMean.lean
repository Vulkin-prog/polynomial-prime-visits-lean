module

public import PolynomialVisits.OnePointTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation of probability laws by nonnegative tests -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory OnePoint
open scoped OnePoint Topology
variable {X : Type*} [TopologicalSpace X] {A : Set (X → ℝ)} {g h : X → ℝ}
variable [MeasurableSpace X] [BorelSpace X]
    {P Q : ProbabilityMeasure X} (ha : Determines A g)
    (he : ∀ h ∈ A, (∫ x, exp (-h x) ∂P) = ∫ x, exp (-h x) ∂Q)

theorem compact_integrable (P : ProbabilityMeasure X) (F : C(OnePoint X,ℝ)) :
    Integrable (fun x : X ↦ F x) P :=
  Integrable.of_bound (F.continuous.comp continuous_coe).aestronglyMeasurable
    ‖F‖ (Eventually.of_forall fun x ↦ F.norm_coe_le_norm x)

def averageLinear (P : ProbabilityMeasure X) : C(OnePoint X,ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∫ x : X, F x ∂P
  map_add' F G := integral_add (compact_integrable P F) (compact_integrable P G)
  map_smul' c F := integral_smul c (fun x : X ↦ F x)

def compactAverage (P : ProbabilityMeasure X) : C(OnePoint X,ℝ) →L[ℝ] ℝ :=
  (averageLinear P).mkContinuous 1 fun F ↦ by
    have hh := norm_integral_le_of_norm_le_const (μ := (P : Measure X)) (f := fun x : X ↦ F x)
      (C := ‖F‖) (Eventually.of_forall fun x ↦ F.norm_coe_le_norm x)
    rw [probReal_univ,mul_one] at hh
    rw [one_mul]
    exact hh

include ha he in
theorem Determines.compact_mean (F : C(OnePoint X,ℝ)) :
    compactAverage P F = compactAverage Q F := by
  let S := lights ha
  have hh : (Algebra.adjoin ℝ (S : Set C(OnePoint X,ℝ)) : Set C(OnePoint X,ℝ)) ⊆
      {F : C(OnePoint X,ℝ) | compactAverage P F = compactAverage Q F} := by
    intro f hf
    change f ∈ (Algebra.adjoin ℝ (S : Set C(OnePoint X,ℝ))).toSubmodule at hf
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at hf
    change compactAverage P f = compactAverage Q f
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨h,hh,hl⟩
      · change (∫ _ : X, (1:ℝ) ∂P) = ∫ _ : X, (1:ℝ) ∂Q
        simp
      · change (∫ a : X, x a ∂P) = ∫ a : X, x a ∂Q
        simp_rw [hl]
        exact he h hh
    | zero => simp
    | add f k _ _ hf hk => rw [map_add,map_add,hf,hk]
    | smul a f _ hf => rw [map_smul,map_smul,hf]
  have hc := isClosed_eq (compactAverage P).continuous (compactAverage Q).continuous
  exact closure_minimal hh hc
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ ha.test_separates F)

def damped (F : BoundedContinuousFunction X ℝ) (g : X → ℝ) (n : ℕ) (x : X) :=
  F x * exp (-(g x / (n+1:ℝ)))

omit [MeasurableSpace X] [BorelSpace X] in
include ha in
theorem Determines.damped_continuous (F : BoundedContinuousFunction X ℝ) (n : ℕ) :
    Continuous (damped F g n) :=
  F.continuous.mul (((ha.continuous _ ha.cost).div_const _).neg.rexp)

omit [MeasurableSpace X] [BorelSpace X] in
include ha in
theorem Determines.damped_zero (F : BoundedContinuousFunction X ℝ) (n : ℕ) :
    Tendsto (damped F g n) (coclosedCompact X) (𝓝 0) := by
  have he := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (ha.proper.atTop_div_const (show 0 < (n:ℝ)+1 by positivity)))).const_mul ‖F‖
  rw [mul_zero] at he
  refine squeeze_zero_norm (fun x ↦ ?_) he
  rw [damped,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (exp_pos _).le

include ha in
theorem Determines.damped_limit (P : ProbabilityMeasure X) (F : BoundedContinuousFunction X ℝ) :
    Tendsto (fun n ↦ ∫ x, damped F g n x ∂P) atTop (𝓝 (∫ x, F x ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖F‖)
    (fun n ↦ (ha.damped_continuous F n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with x
    rw [damped,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (ha.nonneg _ ha.cost x) (by positivity))))).trans (F.norm_coe_le_norm _)
  · filter_upwards with x
    have hu : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa [damped] using (hu.const_div_atTop (g x)).neg.rexp.const_mul (F x)

include ha he in
theorem Determines.equal_mean (F : BoundedContinuousFunction X ℝ) :
    (∫ x, F x ∂P) = ∫ x, F x ∂Q := by
  refine tendsto_nhds_unique_of_eventuallyEq (ha.damped_limit P F) (ha.damped_limit Q F)
    (Eventually.of_forall fun n ↦ ?_)
  exact ha.compact_mean he (OnePoint.continuousMapMk
    ⟨damped F g n, ha.damped_continuous F n⟩ 0 (ha.damped_zero F n))

include ha he in
theorem Determines.ext [HasOuterApproxClosed X] : P = Q := by
  apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).injective
  exact FiniteMeasure.ext_of_forall_integral_eq fun F ↦ ha.equal_mean he F

end Occupation

end
end
end PolynomialVisits
