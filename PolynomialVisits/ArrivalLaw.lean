module

public import PolynomialVisits.GapIndex
public import PolynomialVisits.StepLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Factoring an ordered string of visits, including the first time -/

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

/-- Treat zero as the start of the walk. The grid only observes positive times. -/
def startAt {X : Type*} [Zero X] (Y : ℕ → X) (j : ℕ) := if j = 0 then 0 else Y j

theorem startAt_pos {X : Type*} [Zero X] (Y : ℕ → X) {j : ℕ} (hj : 0 < j) :
    startAt Y j = Y j := ite_eq_right hj.ne'

/-- Independence of all the successive increments on an ordered grid.
This condition is stronger than the two-time marginal laws. -/
def Walk (μ : Measure Ω) (T : ℕ) (Y : ℕ → Ω → E) : Prop :=
  ∀ (q : ℕ) (t : Fin q → ℕ), t ∈ ordered q T →
    iIndepFun (fun i ↦ Y (t i) - startAt Y (prior t i)) μ

def stepChance (μ : Measure Ω) (Y : ℕ → Ω → E) (i j : ℕ) :=
  hitProb μ (Y j - startAt Y i)

omit [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω] in
theorem level_chain (ht : t ∈ ordered q T) (x : Fin q → E) (ω : Ω) :
    (∀ i, Y (t i) ω = x i) ↔
      ∀ i, (Y (t i) - startAt Y (prior t i)) ω = x i - prior x i := by
  obtain ⟨hp,_⟩ := mem_ordered.mp ht
  cases q with
  | zero => simp
  | succ q =>
    constructor
    · intro h i
      rw [Pi.sub_apply,h]
      induction i using Fin.cases with
      | zero => simp [startAt]
      | succ i =>
        rw [prior_succ,prior_succ,startAt_pos _ (hp i.castSucc).1,h]
    · intro h i
      induction i using Fin.induction with
      | zero => simpa [startAt] using h 0
      | succ i ih =>
        have e := h i.succ
        rw [Pi.sub_apply,prior_succ,prior_succ,startAt_pos _ (hp i.castSucc).1,ih] at e
        exact sub_left_inj.mp e

theorem Walk.factor (W : Walk μ T Y) (ht : t ∈ ordered q T) (x : Fin q → E) :
    μ.real {ω | ∀ i, Y (t i) ω = x i} =
      ∏ i, stepChance μ Y (prior t i) (t i) (x i - prior x i) := by
  let v (i : Fin q) := Y (t i) - startAt Y (prior t i)
  let A (i : Fin q) := v i ⁻¹' ({x i - prior x i} : Set E)
  have he : {ω | ∀ i, Y (t i) ω = x i} = ⋂ i, A i := by
    ext ω
    rw [Set.mem_ofPred,Set.mem_iInter,level_chain ht]
    rfl
  have hh : μ (⋂ i, A i) = ∏ i, μ (A i) :=
    (W q t ht).meas_iInter (s := A) fun i ↦ ⟨_,measurableSet_singleton _,rfl⟩
  rw [he,measureReal_def,hh,ENNReal.toReal_prod]
  rfl

end Occupation

end
end
end PolynomialVisits
