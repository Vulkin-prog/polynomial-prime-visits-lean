module

public import PolynomialVisits.ProcessSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All marginal and increment inputs for the covariance computation -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M j l h : ℕ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] {φ : (ι → ℤ) →+ (κ → ℤ)}
  {b : ι → ℝ} {D B E K : ℝ} {S : Finset ℕ}

structure Observations (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (L M : ℕ) (S : Finset ℕ) (b : ι → ℝ) (B D : ℝ) : Prop where
  model : Counts μ r N L M
  times : S ⊆ Icc L M
  meas : ∀ j ∈ S, ∀ i, Measurable (N i j)
  linear : ∀ j ∈ S, LinearRange b (fun i ↦ r i j) j B D

variable (H : Observations μ r N L M S b B D)
  (q : PoissonBounds φ B (2*D) K)
  {x y : κ → ℤ}

include H

omit [DecidableEq ι] [IsProbabilityMeasure μ] [Fintype ι] in
theorem Observations.positive_time (hj : j ∈ S) : 0 < j := by
  exact_mod_cast (H.linear j hj).start

omit [DecidableEq ι] [IsProbabilityMeasure μ] [Fintype ι] in
theorem Observations.subset : S ⊆ Icc 1 M :=
  fun _ hj ↦ mem_Icc.mpr ⟨H.positive_time hj,(mem_Icc.mp (H.times hj)).2⟩

omit [DecidableEq ι] [IsProbabilityMeasure μ] [Fintype ι] in
theorem Observations.range (hj : j ∈ S) : LinearRange b (fun i ↦ r i j) j B (2*D) := by
  have hm := H.linear j hj
  exact ⟨hm.start, by linarith [hm.pos],hm.slope,hm.bound,
    fun i ↦ (hm.close i).trans (by linarith [hm.pos])⟩

omit [DecidableEq ι] [Fintype ι] in
theorem Observations.increment (hj : j ∈ S) (hl : l ∈ S) (hlt : j < l) :
    LinearRange b (incRate r j l) (↑(l-j):ℝ) B (2*D) := by
  have hx := H.linear j hj
  have hy := H.linear l hl
  refine ⟨by exact_mod_cast (show 1 ≤ l-j by omega),by linarith [hx.pos],hx.slope,hx.bound,?_⟩
  intro i
  rw [incRate,NNReal.coe_sub (H.model.rate_mono (H.times hj) (H.times hl) hlt.le i),
    Nat.cast_sub hlt.le]
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (hx.close i)).1,
    (abs_le.mp (hx.close i)).2,(abs_le.mp (hy.close i)).1,(abs_le.mp (hy.close i)).2])

omit [DecidableEq ι] [Fintype κ] in
theorem Observations.law (hj : j ∈ S) (φ : (ι → ℤ) →+ (κ → ℤ)) :
    hitProb μ (modelAt φ N j) = pushMass φ (qMass (fun i ↦ r i j)) := by
  have hy := liftN_measurable (H.meas j hj)
  have he : qMass (fun i ↦ r i j) = fun x ↦ μ.real {ω | liftN N j ω = x} := by
    funext x
    have hh := congrFun (H.model.poisson_law (H.times hj)) x
    rw [qC, one_cell hy, Complex.ofReal_inj] at hh
    exact hh
  funext k
  rw [he,push_probability φ hy]
  rfl

omit [DecidableEq ι] [Fintype κ] in
theorem Observations.indep (hj : j ∈ S) (hl : l ∈ S) (hjl : j ≤ l)
    (φ : (ι → ℤ) →+ (κ → ℤ)) :
    IndepFun (modelAt φ N j) (modelAt φ N l - modelAt φ N j) μ := by
  have hi := H.model.independent_increments (H.times hj) (H.times hl) hjl (H.meas j hj) (H.meas l hl)
  have hm : Measurable φ := .of_discrete
  have he : modelAt φ N l - modelAt φ N j = φ ∘ (liftN N l - liftN N j) := by
    funext ω
    simp only [modelAt,Function.comp_apply,Pi.sub_apply,map_sub]
  rw [he]
  exact hi.comp hm hm

omit [DecidableEq ι] [Fintype κ] in
theorem Observations.transition (hj : j ∈ S) (hl : l ∈ S) (hjl : j ≤ l)
    (φ : (ι → ℤ) →+ (κ → ℤ)) :
    hitProb μ (modelAt φ N l - modelAt φ N j) = pushMass φ (qMass (incRate r j l)) := by
  have hx := liftN_measurable (H.meas j hj)
  have hy := liftN_measurable (H.meas l hl)
  have he : (fun x ↦ μ.real {ω | (liftN N l - liftN N j) ω = x}) = qMass (incRate r j l) :=
    funext (H.model.increment_law (H.times hj) (H.times hl) hjl (H.meas j hj) (H.meas l hl))
  funext k
  rw [← he,push_probability φ (hy.sub hx)]
  simp only [hitProb,modelAt,Function.comp_apply,Pi.sub_apply,map_sub]

end
end
end PolynomialVisits
