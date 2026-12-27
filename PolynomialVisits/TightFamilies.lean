module

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compactness of families with a bounded mean cost and compact sublevels -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology ENNReal
variable {X α : Type*} [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [BorelSpace X]
    {l : Filter α} {P : α → ProbabilityMeasure X} {g : X → ℝ} {M : ℝ}

def MeanBound (g : X → ℝ) (M : ℝ) (Q : ProbabilityMeasure X) :=
  Integrable g Q ∧ (∫ x, g x ∂Q) ≤ M

omit [T2Space X] [BorelSpace X] in
theorem mean_tight (hg : ∀ x, 0 ≤ g x) (hk : ∀ a : ℝ, 0 ≤ a → IsCompact {x | g x ≤ a})
    (M : ℝ) :
    IsTightMeasureSet {μ : Measure X | ∃ Q : ProbabilityMeasure X, MeanBound g M Q ∧
      (Q : Measure X) = μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ ↦ he ▸ le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' he
  let a := (|M|+1) / ε.toReal
  have ha : 0 < a := by unfold a; positivity
  refine ⟨_,hk a ha.le,?_⟩
  rintro μ ⟨Q,hQ,rfl⟩
  have hh := (mul_meas_ge_le_integral_of_nonneg (μ := (Q : Measure X)) (f := g)
    (Eventually.of_forall hg) hQ.1 a).trans hQ.2
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) he]
  refine (measureReal_mono (μ := (Q : Measure X))
    (show {x | g x ≤ a}ᶜ ⊆ {x | a ≤ g x} from fun x hx ↦ (lt_of_not_ge (show ¬g x ≤ a from hx)).le)).trans ?_
  apply le_of_mul_le_mul_left _ ha
  exact hh.trans (by unfold a; rw [div_mul_cancel₀ _ hp.ne']; linarith [le_abs_self M])

theorem compact_laws (hg : ∀ x, 0 ≤ g x) (hk : ∀ a : ℝ, 0 ≤ a → IsCompact {x | g x ≤ a})
    (h : ∀ᶠ n in l, MeanBound g M (P n)) :
    ∃ S : Set (ProbabilityMeasure X), IsCompact S ∧ ∀ᶠ n in l, P n ∈ S := by
  refine ⟨closure {Q | MeanBound g M Q},isCompact_closure_of_isTightMeasureSet
    (mean_tight hg hk M),h.mono fun _ he ↦ subset_closure he⟩

omit [T2Space X] in
theorem compact_limit {S : Set (ProbabilityMeasure X)} (hs : IsCompact S)
    (h : ∀ᶠ n in l, P n ∈ S) {u : Ultrafilter α} (hu : (u : Filter α) ≤ l) :
    ∃ Q, Tendsto P (u : Filter α) (𝓝 Q) := by
  obtain ⟨Q,_,hQ⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hs (Ultrafilter.map P u)
    (Ultrafilter.mem_map.mpr (hu h))
  rw [Ultrafilter.coe_map] at hQ
  exact ⟨Q,hQ⟩

omit [T2Space X] in
theorem unique_law [l.NeBot] {S : Set (ProbabilityMeasure X)} (hs : IsCompact S)
    (h : ∀ᶠ n in l, P n ∈ S)
    (he : ∀ (u v : Ultrafilter α), (u : Filter α) ≤ l → (v : Filter α) ≤ l →
      ∀ Q Q', Tendsto P (u : Filter α) (𝓝 Q) → Tendsto P (v : Filter α) (𝓝 Q') → Q = Q') :
    ∃ Q, Tendsto P l (𝓝 Q) := by
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le l
  obtain ⟨Q,hQ⟩ := compact_limit hs h hu
  refine ⟨Q,(tendsto_iff_ultrafilter _ _ _).mpr fun v hv ↦ ?_⟩
  obtain ⟨Q',hQ'⟩ := compact_limit hs h hv
  rwa [he u v hu hv Q Q' hQ hQ']

end Occupation

end
end
end PolynomialVisits
