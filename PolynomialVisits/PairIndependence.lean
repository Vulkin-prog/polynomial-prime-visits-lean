module

public import PolynomialVisits.PoissonIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From independent pairs to independent vectors on a countable lattice -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ι → Ω → ℤ}

theorem vector_singleton {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : ι → Ω → A} (hz : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ) (k : ι → A) :
    μ {ω | (fun i ↦ Z i ω) = k} = ∏ i, μ {ω | Z i ω = k i} := by
  have he : {ω | (fun i ↦ Z i ω) = k} = (fun ω i ↦ Z i ω) ⁻¹' {k} := rfl
  rw [he,← Measure.map_apply (Measurable.of_eval hz) (measurableSet_singleton _),
    hi.map_fun_eq_pi_map (fun i ↦ (hz i).aemeasurable), Measure.pi_singleton]
  exact prod_congr rfl fun i _ ↦ Measure.map_apply (hz i) (measurableSet_singleton _)

theorem independent_vectors (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i))
    (hi : iIndepFun (fun i ω ↦ (X i ω,Y i ω)) μ)
    (hp : ∀ i, IndepFun (X i) (Y i) μ) :
    IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) μ := by
  have ha := Measurable.of_eval hx
  have hb := Measurable.of_eval hy
  rw [indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable]
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  have hxy : {(x,y)} = ({x} : Set (ι → ℤ)) ×ˢ ({y} : Set (ι → ℤ)) := by simp
  rw [Measure.map_apply (ha.prodMk hb) (measurableSet_singleton _), hxy,
    Measure.prod_prod,Measure.map_apply ha (measurableSet_singleton _),
    Measure.map_apply hb (measurableSet_singleton _)]
  have he : (fun ω ↦ ((fun i ↦ X i ω),(fun i ↦ Y i ω))) ⁻¹' ({x} ×ˢ {y}) =
      {ω | (fun i ↦ (X i ω,Y i ω)) = fun i ↦ (x i,y i)} := by
    ext ω
    simp [funext_iff,forall_and]
  rw [he, vector_singleton (fun i ↦ (hx i).prodMk (hy i)) hi]
  have hi₁ : iIndepFun X μ := hi.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hi₂ : iIndepFun Y μ := hi.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  change _ = μ {ω | (fun i ↦ X i ω) = x} * μ {ω | (fun i ↦ Y i ω) = y}
  rw [vector_singleton hx hi₁,vector_singleton hy hi₂,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [Prod.mk.injEq]
  exact (hp i).measure_inter_preimage_eq_mul {x i} {y i}
      (measurableSet_singleton _) (measurableSet_singleton _)

end
end
end PolynomialVisits
