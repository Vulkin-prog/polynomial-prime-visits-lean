module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Resampling one coordinate of a finite product of discrete laws -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

universe u v w z

variable {I : Type z} [Fintype I] [DecidableEq I] {Ω : I → Type w}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

def refresh (i : I) (z : (∀ j, Ω j) × Ω i) := Function.update z.1 i z.2

theorem measure_refresh (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : I) :
    MeasurePreserving (refresh (Ω := Ω) i) ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨Measurable.of_discrete, (Measure.pi_eq ?_).symm⟩
  intro s _
  let V := Function.update s i (Set.univ : Set (Ω i))
  have he : refresh (Ω := Ω) i ⁻¹' (Set.univ.pi s) = (Set.univ.pi V) ×ˢ s i := by
    ext z
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_,by simpa [refresh] using h i⟩,fun h j ↦ ?_⟩
    · by_cases hj : j = i
      · subst j; simp [V]
      simpa [refresh,V,hj] using h j
    by_cases hj : j = i
    · subst j; simpa [refresh] using h.2
    simpa [refresh,V,hj] using h.1 j
  rw [Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet,he,Measure.prod_prod,Measure.pi_pi,
    ←mul_prod_erase univ (fun j ↦ μ j (V j)) (mem_univ i),
    ←mul_prod_erase univ (fun j ↦ μ j (s j)) (mem_univ i)]
  rw [show V i = Set.univ by simp [V],measure_univ,one_mul,mul_comm]
  exact congrArg (μ i (s i) * ·) (prod_congr rfl fun j hj ↦
    by simp [V,(mem_erase.mp hj).1])

theorem resample_bound {i : I} {S T : Set (∀ j, Ω j)} {a c : ℝ}
    (h : ∀ x, a * (μ i).real {y | Function.update x i y ∈ S} ≤ T.indicator (fun _ ↦ c) x) :
    a * (Measure.pi μ).real S ≤ c * (Measure.pi μ).real T := by
  let V := refresh i ⁻¹' S
  let M := Measure.pi μ
  have hm : MeasurableSet V := (Set.to_countable _).measurableSet
  have ht : MeasurableSet T := (Set.to_countable _).measurableSet
  have he : Integrable (V.indicator 1 : _ → ℝ) (M.prod (μ i)) :=
    (integrable_const (1:ℝ)).indicator hm
  have hi := he.integral_prod_left.const_mul a
  rw [←(measure_refresh μ i).measureReal_preimage
    (Set.to_countable S).measurableSet.nullMeasurableSet,←integral_indicator_one hm,
    integral_prod _ he,←integral_const_mul]
  refine (integral_mono hi ((integrable_const c).indicator ht) ?_).trans_eq ?_
  · intro x
    have hh := h x
    let Vx := {y | Function.update x i y ∈ S}
    rw [←integral_indicator_one (Set.to_countable Vx).measurableSet] at hh
    exact hh
  rw [integral_indicator ht,setIntegral_const,smul_eq_mul,mul_comm]

end
end
end PolynomialVisits
