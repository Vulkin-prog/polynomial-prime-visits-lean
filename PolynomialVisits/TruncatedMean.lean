module

public import PolynomialVisits.JointMethod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering an unbounded nonnegative mean from bounded truncations -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
variable {X α : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter α} {P : α → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    {g : X → ℝ} {a b M : ℝ} (hc : Continuous g) (hn : ∀ x, 0 ≤ g x)

omit [MeasurableSpace X] [BorelSpace X] in
def clipped (hc : Continuous g) (hn : ∀ x, 0 ≤ g x) (hM : 0 ≤ M) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x ↦ min (g x) M,hc.min continuous_const⟩ M fun x y ↦ by
    change dist (min (g x) M) (min (g y) M) ≤ M
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [le_min (hn x) hM,le_min (hn y) hM,min_le_right (g x) M,
      min_le_right (g y) M]

include hc hn in
theorem truncation_band (Q : ProbabilityMeasure X) (hi : Integrable g Q)
    (hj : Integrable (fun x ↦ g x ^ 2) Q) (hM : 0 < M) :
    (∫ x, g x ∂Q) - (∫ x, g x^2 ∂Q) / M ≤ (∫ x, min (g x) M ∂Q) ∧
    (∫ x, min (g x) M ∂Q) ≤ ∫ x, g x ∂Q := by
  have ht : Integrable (fun x ↦ min (g x) M) Q := (clipped hc hn hM.le).integrable _
  refine ⟨?_,integral_mono ht hi fun _ ↦ min_le_left ..⟩
  rw [← integral_div,← integral_sub hi (hj.div_const _)]
  refine integral_mono (hi.sub (hj.div_const _)) ht fun x ↦ ?_
  change g x - g x^2 / M ≤ min (g x) M
  refine le_min (sub_le_self _ (by positivity)) ?_
  rw [sub_le_comm,le_div_iff₀ hM]
  nlinarith [sq_nonneg (g x - M),mul_nonneg (hn x) hM.le]

include hc hn in
theorem recover_mean (Q : ProbabilityMeasure X)
    (he : Tendsto (fun n : ℕ ↦ ∫ x, min (g x) ((n:ℝ)+1) ∂Q) atTop (𝓝 a)) :
    Integrable g Q ∧ (∫ x, g x ∂Q) = a := by
  have hi (n : ℕ) : Integrable (fun x ↦ min (g x) ((n:ℝ)+1)) Q :=
    (clipped hc hn (show (0:ℝ) ≤ n+1 by positivity)).integrable _
  have hn' (n : ℕ) : 0 ≤ᵐ[(Q : Measure X)] (fun x ↦ min (g x) ((n:ℝ)+1)) :=
    Eventually.of_forall fun x ↦ le_min (hn x) (by positivity)
  have he' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
  simp only [Function.comp_def] at he'
  simp_rw [ofReal_integral_eq_lintegral_ofReal (hi _) (hn' _)] at he'
  have hu : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht := lintegral_tendsto_of_tendsto_of_monotone
    (μ := (Q : Measure X)) (F := fun x ↦ ENNReal.ofReal (g x))
    (f := fun n x ↦ ENNReal.ofReal (min (g x) ((n:ℝ)+1)))
    (fun _ ↦ (hc.measurable.min measurable_const).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun x i j hij ↦ ENNReal.ofReal_le_ofReal
      (min_le_min le_rfl (by gcongr))) (Eventually.of_forall fun x ↦
        (tendsto_const_nhds.congr' ((hu.eventually (eventually_ge_atTop (g x))).mono
          fun _ hx ↦ congrArg ENNReal.ofReal (min_eq_left hx).symm)))
  have heq := tendsto_nhds_unique ht he'
  have hp : 0 ≤ a := ge_of_tendsto' he fun n ↦ integral_nonneg_of_ae (hn' _)
  have hnn : 0 ≤ᵐ[(Q : Measure X)] g := Eventually.of_forall hn
  have hgi : Integrable g Q := ⟨hc.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (heq.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hnn] at heq
  exact ⟨hgi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) hp).mp heq⟩

include hc hn in
theorem expectation_limit [l.NeBot] (hw : Tendsto P l (𝓝 Q))
    (hi : ∀ᶠ i in l, Integrable g (P i) ∧ Integrable (fun x ↦ g x ^ 2) (P i))
    (he : Tendsto (fun i ↦ ∫ x, g x ∂(P i : Measure X)) l (𝓝 a))
    (hj : Tendsto (fun i ↦ ∫ x, g x^2 ∂(P i : Measure X)) l (𝓝 b)) :
    Integrable g Q ∧ (∫ x, g x ∂Q) = a := by
  have ht (n : ℕ) : Tendsto (fun i ↦ ∫ x, min (g x) ((n:ℝ)+1) ∂(P i : Measure X)) l
      (𝓝 (∫ x, min (g x) ((n:ℝ)+1) ∂Q)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw)
      (clipped hc hn (show (0:ℝ) ≤ n+1 by positivity))
  have hu : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ ↦ a - b / ((n:ℝ)+1)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := b)).div_atTop hu)
  apply recover_mean hc hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hv tendsto_const_nhds ?_ ?_
  · intro n
    exact le_of_tendsto_of_tendsto (he.sub (hj.div_const _)) (ht n) (hi.mono fun i h ↦
      (truncation_band hc hn (P i) h.1 h.2 (show (0:ℝ) < n+1 by positivity)).1)
  · intro n
    exact le_of_tendsto_of_tendsto (ht n) he (hi.mono fun i h ↦
      (truncation_band hc hn (P i) h.1 h.2 (show (0:ℝ) < n+1 by positivity)).2)

end Occupation

end
end
end PolynomialVisits
