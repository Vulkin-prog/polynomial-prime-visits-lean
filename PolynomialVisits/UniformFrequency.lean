module

public import PolynomialVisits.BlockPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting events in a finite uniform sample -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {D' β : Type*}

theorem Equiprobable.mean_real {Ξ : Type*} [MeasurableSpace Ξ] [Countable Ξ]
    [MeasurableSingletonClass Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ξ → D'} {E : Finset D'} (he : Equiprobable ν X E) (f : D' → ℝ) :
    (∫ z, f (X z) ∂ν) = (∑ x ∈ E, f x) / E.card := by
  let A (x : D') := {z | X z = x}
  have hm (x : D') : MeasurableSet (A x) := (Set.to_countable _).measurableSet
  have h : (fun z ↦ f (X z)) =ᵐ[ν]
      fun z ↦ ∑ x ∈ E, (A x).indicator (fun _ ↦ f x) z := by
    filter_upwards [he.1] with z hz
    simp [Set.indicator,A,hz]
  rw [integral_congr_ae h,integral_finsetSum _ (fun x _ ↦
    (integrable_const _).indicator (hm x)),Finset.sum_div]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [integral_indicator_const _ (hm x),show ν.real (A x) = 1/E.card from he.2 x hx]
  simp [div_eq_mul_inv,mul_comm]


theorem Equiprobable.frequency {Ξ : Type*} [MeasurableSpace Ξ] [Countable Ξ]
    [MeasurableSingletonClass Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ξ → D'} {E : Finset D'} (he : Equiprobable ν X E)
    {Y : Ξ → β} {Z : D' → β} (hy : ∀ z, Y z = Z (X z)) (k : β) :
    ν.real {z | Y z = k} =
      (∑ a ∈ E, if Z a = k then (1:ℝ) else 0) / E.card := by
  let A := {z | Y z = k}
  have hh : MeasurableSet A := (Set.to_countable _).measurableSet
  rw [←he.mean_real (fun a ↦ if Z a = k then (1:ℝ) else 0)]
  refine Eq.trans (b := ∫ z, A.indicator (fun _ ↦ (1:ℝ)) z ∂ν) ?_ ?_
  · rw [integral_indicator_const _ hh,smul_eq_mul,mul_one]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp only [Set.indicator,A,Set.mem_ofPred,hy]

end
end
end PolynomialVisits
