module

public import PolynomialVisits.Completeness

/-! # The single-time Poisson law

Specialization to the product probability space removes every dynamical
hypothesis from completeness and the finite synthesis estimate.
-/

namespace PolynomialVisits
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t : ι → ℝ≥0}

private theorem fixed_counts (t : ι → ℝ≥0) :
    Counts (Measure.pi (fun a ↦ poissonMeasure (t a))) (fun a _ ↦ t a)
      (fun a _ x ↦ x a) 1 1 := by
  constructor
  · intro a _ _
    exact (measurePreserving_eval (fun b ↦ poissonMeasure (t b)) a).hasLaw
  · intro a _ _ _ _ _
    exact ⟨fun _ ↦ 0, aemeasurable_const, indepFun_const_right _ _,
      Filter.Eventually.of_forall fun x ↦ Nat.add_zero (x a)⟩
  · intro _ _ _ _ _
    exact iIndepFun_pi (X := fun _ n ↦ (n,n)) (fun _ ↦ .of_discrete)

omit [Fintype ι] in
private theorem fixed_rates (ht : ∀ a, 0 < (t a : ℝ)) :
    Rates (fun a _ ↦ (t a : ℝ)) 1 1 1 := by
  refine ⟨le_rfl, fun a _ _ ↦ ht a, fun _ _ _ _ _ _ ↦ le_rfl, ?_⟩
  intro _ _ _ _
  omega

/-- Completeness for every finite product of Poisson laws of positive rates. -/
theorem charlier_complete (ht : ∀ a, 0 < (t a : ℝ))
    (g : (ι → ℕ) → ℂ) (hg : MemLp g 2 (Measure.pi (fun a ↦ poissonMeasure (t a))))
    (ho : ∀ α, (∫ x, g x * (charlierProd t α x : ℂ)
      ∂Measure.pi (fun a ↦ poissonMeasure (t a))) = 0) : ∀ x, g x = 0 :=
  (fixed_counts t).complete (fixed_rates ht) (mem_Icc.mpr ⟨le_rfl, le_rfl⟩) g hg ho

theorem synthesisBound_of_positive (ht : ∀ a, 0 < (t a : ℝ)) : SynthesisBound t :=
  (fixed_counts t).synthesis_bound (mem_Icc.mpr ⟨le_rfl, le_rfl⟩) (fixed_rates ht)

end
end
end PolynomialVisits
