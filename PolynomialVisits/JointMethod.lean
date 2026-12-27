module

public import PolynomialVisits.OnePointMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Laplace convergence criterion for joint laws on spaces with a proper cost -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory OnePoint
open scoped OnePoint Topology
variable {X : Type*} [TopologicalSpace X] {A : Set (X → ℝ)} {g h : X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] {α : Type*} {l : Filter α}
    {P : α → ProbabilityMeasure X} {Q : ProbabilityMeasure X} {M : ℝ} (ha : Determines A g)

def functional (Q : ProbabilityMeasure X) (h : X → ℝ) :=
  ∫ x, exp (-h x) ∂Q

include ha in
theorem Determines.functional_limit (hh : h ∈ A) (hp : Tendsto P l (𝓝 Q)) :
    Tendsto (fun u ↦ functional (P u) h) l (𝓝 (functional Q h)) := by
  refine ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le
    1 (ha.continuous _ hh).neg.rexp ?_ hp
  intro x
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (ha.nonneg _ hh x))

variable [T2Space X] (hm : ∀ᶠ u in l, MeanBound g M (P u))

include ha hm in
theorem Determines.weak_limit
    (he : ∀ h ∈ A, Tendsto (fun u ↦ functional (P u) h) l (𝓝 (functional Q h))) :
    Tendsto P l (𝓝 Q) := by
  obtain ⟨S,hS,hs⟩ := compact_laws (ha.nonneg _ ha.cost) ha.sublevel hm
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun r hr ↦ ?_
  obtain ⟨Q',hQ'⟩ := compact_limit hS hs hr
  have hh (h : X → ℝ) (hh : h ∈ A) : functional Q' h = functional Q h :=
    tendsto_nhds_unique (ha.functional_limit hh hQ') ((he h hh).mono_left hr)
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun F ↦ ?_
  rw [← ha.equal_mean hh F]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ' F

include ha hm in
theorem Determines.exists_limit [l.NeBot]
    (he : ∀ h ∈ A, ∃ y, Tendsto (fun u ↦ functional (P u) h) l (𝓝 y)) :
    ∃ Q, Tendsto P l (𝓝 Q) := by
  obtain ⟨S,hS,hs⟩ := compact_laws (ha.nonneg _ ha.cost) ha.sublevel hm
  obtain ⟨r,hr⟩ := Ultrafilter.exists_le l
  obtain ⟨Q,hQ⟩ := compact_limit hS hs hr
  refine ⟨Q,ha.weak_limit hm (fun h hh ↦ ?_)⟩
  obtain ⟨y,hy⟩ := he h hh
  rwa [tendsto_nhds_unique (ha.functional_limit hh hQ) (hy.mono_left hr)]

end Occupation

end
end
end PolynomialVisits
