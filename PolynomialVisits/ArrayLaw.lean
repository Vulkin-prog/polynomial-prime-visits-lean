module

public import PolynomialVisits.ArrayMeasure
import Mathlib.Tactic.Positivity

/-! # The full Poisson array law in either order of the indices -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {R : Matched P s E W} {G : WithCounts R}

open MeasureTheory ProbabilityTheory

abbrev rateGrid (P : ι → ℤ[X]) (p : W) (i : ι) := poissonMeasure (hitRate P p i)

theorem poisson_atom_pi (P : ι → ℤ[X]) (W : Finset ℕ) (u : ListSpace ι W) :
    ENNReal.ofReal (poissonArray P W u) =
      ∏ p : W, ∏ i : ι, rateGrid P p i {u p i} := by
  unfold poissonArray poissonList poissonWeight rateGrid
  rw [ENNReal.ofReal_prod_of_nonneg (by intro p _; unfold mass; positivity)]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [ENNReal.ofReal_prod_of_nonneg (by intro i _; unfold mass; positivity)]
  exact prod_congr rfl fun i _ ↦ (poissonMeasure_singleton _ _).symm

namespace WithCounts

variable (G : WithCounts R) (h : RootLimit P C)

include h in
theorem poisson_atom (u : ListSpace ι W) :
    G.measure {z | z.2.2 = u} = ∏ p : W, ∏ i : ι, rateGrid P p i {u p i} := by
  rw [G.measure_prob,G.array_event h (fun a ↦ a = u),point_prob,poisson_atom_pi]

include h in
theorem grid :
    HasLaw (fun z : Space ι W ↦ z.2.2)
      (Measure.pi (fun p : W ↦ Measure.pi (rateGrid P p))) G.measure := by
  refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun u ↦ ?_⟩
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _),Measure.pi_singleton]
  simp only [Measure.pi_singleton]
  exact G.poisson_atom h u

include h in
theorem by_coordinates :
    HasLaw (fun (z : Space ι W) (i : ι) (p : W) ↦ z.2.2 p i)
      (Measure.pi (fun i : ι ↦ Measure.pi (fun p : W ↦ rateGrid P p i))) G.measure := by
  refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun u ↦ ?_⟩
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _),Measure.pi_singleton]
  change G.measure {z | (fun i p ↦ z.2.2 p i) = u} = _
  have he : {z : Space ι W | (fun i p ↦ z.2.2 p i) = u} =
      {z : Space ι W | z.2.2 = fun p i ↦ u i p} := by
    ext z
    simp only [Set.mem_ofPred_eq,funext_iff]
    exact forall_comm
  rw [he,G.poisson_atom h,Finset.prod_comm]
  simp only [Measure.pi_singleton]

end WithCounts

end
end
end PolynomialVisits.Valuations
