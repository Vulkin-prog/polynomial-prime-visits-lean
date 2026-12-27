module

public import PolynomialVisits.ArrivalLaw
public import PolynomialVisits.Observations
public import PolynomialVisits.LocalGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform lattice bounds for each gap including the first -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ}
    {L M i j T d q : ℕ} {φ : (ι → ℤ) →+ (κ → ℤ)}
    {b : ι → ℝ} {D B E K : ℝ} {l : κ → ι → ℤ}

/-- Finite horizon inputs for bounds on every occupation moment. -/
structure Kernel {A : Type*} [AddCommGroup A] [MeasurableSpace A]
    (μ : Measure Ω) (T d : ℕ) (Y : ℕ → Ω → A) (K : ℝ) : Prop where
  walk : Walk μ T Y
  meas : ∀ j ∈ Icc 1 T, Measurable (Y j)
  pos : 0 < K
  peak : ∀ ⦃i j⦄, i < j → j ≤ T → ∀ x, atomScale d (j-i) * stepChance μ Y i j x ≤ K

variable (H : Observations μ r N L M (Icc 1 T) b B D)

include H

omit [Fintype κ] in
theorem step_distribution (hi : i < j) (hj : j ≤ T)
    (φ : (ι → ℤ) →+ (κ → ℤ)) :
    ∃ t, LinearRange b t (↑(j-i):ℝ) B (2*D) ∧
      stepChance μ (modelAt φ N) i j = pushMass φ (qMass t) := by
  have hn : j ∈ Icc 1 T := mem_Icc.mpr ⟨by omega,hj⟩
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · rw [Nat.sub_zero]
    refine ⟨_,H.range hn,?_⟩
    simpa [stepChance,startAt] using H.law hn φ
  · have hm : i ∈ Icc 1 T := mem_Icc.mpr ⟨hp,hi.le.trans hj⟩
    refine ⟨_,H.increment hm hn hi,?_⟩
    rw [stepChance,startAt_pos _ hp,H.transition hm hn hi.le]

theorem model_kernel [DecidableEq ι] (P : PoissonBounds φ B (2*D) K)
    (W : Walk μ T (modelAt φ N)) : Kernel μ T (Fintype.card κ) (modelAt φ N) K := by
  refine ⟨W,fun j hj ↦ modelAt_measurable φ (H.meas j hj),P.positive,?_⟩
  intro i j hi hj x
  obtain ⟨t,ht,he⟩ := step_distribution H hi hj φ
  rw [he]
  exact P.peak ht x

theorem step_gaussian [DecidableEq ι] [DecidableEq κ] (hl : Lifts φ l)
    (hi : i < j) (hj : j ≤ T) (x : κ → ℤ) :
    √(↑(j-i):ℝ) * |atomScale (Fintype.card κ) (j-i) * stepChance μ (modelAt φ N) i j x -
        normalProfile φ b (↑(j-i):ℝ) x| ≤ gaussianPrice φ l B (2*D) := by
  obtain ⟨t,ht,he⟩ := step_distribution H hi hj φ
  rw [he]
  exact hl.local_gaussian ht x

end Occupation

end
end
end PolynomialVisits
