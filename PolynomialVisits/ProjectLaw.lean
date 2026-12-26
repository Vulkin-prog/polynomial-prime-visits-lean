module

public import PolynomialVisits.ProjectedCost
public import PolynomialVisits.CountLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted random variables, Poisson laws and translations on the image lattice -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω → ℂ} {W K P C D : ℝ}

theorem pushMass_law [Countable X] [MeasurableSpace X] [MeasurableEq X]
    (φ : X → Y) {Z : Ω → X} (hZ : Measurable Z) (hF : Integrable F μ) (y : Y) :
    pushMass φ (weightedLaw μ F Z) y = weightedLaw μ F (φ ∘ Z) y := by
  let s (x : φ ⁻¹' {y}) := {ω | Z ω = (x : X)}
  have hm (x) : MeasurableSet (s x) := measurableSet_eq_fun hZ measurable_const
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro x z hx
    apply Set.disjoint_left.mpr
    intro ω h h'
    exact hx (Subtype.ext (Eq.trans (Eq.symm h) h'))
  have he : {ω | (φ ∘ Z) ω = y} = ⋃ x, s x := by
    ext ω
    constructor
    · exact fun h ↦ Set.mem_iUnion.mpr ⟨⟨Z ω,h⟩,rfl⟩
    · intro h
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp h
      exact (congrArg φ (show Z ω = x from hx)).trans x.property
  unfold pushMass weightedLaw
  rw [he, integral_indicator (MeasurableSet.iUnion hm), integral_iUnion hm hd hF.integrableOn]
  exact tsum_congr fun x ↦ integral_indicator (hm x)

theorem pushMass_translate [AddCommGroup X] [AddCommGroup Y] {E : Type*}
    [NormedAddCommGroup E] (φ : X →+ Y) (v : X) (f : X → E) (y : Y) :
    pushMass φ (fun x ↦ f (x-v)) y = pushMass φ f (y-φ v) := by
  let e : (φ ⁻¹' {y}) ≃ (φ ⁻¹' {y-φ v}) :=
    (Equiv.subRight v).subtypeEquiv (fun x ↦ by
      change φ x = y ↔ φ (x - v) = y - φ v
      rw [map_sub, sub_left_inj])
  exact e.tsum_eq (fun z ↦ f z)

theorem pushMass_sum_finset {I : Type*} (φ : X → Y) {s : Finset I} {g : I → X → ℂ}
    (h : ∀ i ∈ s, Summable (g i)) (y : Y) :
    pushMass φ (fun x ↦ ∑ i ∈ s, g i x) y = ∑ i ∈ s, pushMass φ (g i) y :=
  Summable.tsum_finsetSum (f := fun i (b : φ ⁻¹' {y}) ↦ g i b)
    (fun i hi ↦ (h i hi).subtype _)

variable [Fintype ι] {t : ι → ℝ≥0}

omit [Fintype ι] in
theorem asInt_range (x : ι → ℤ) (hx : ∀ a, 0 ≤ x a) : x ∈ Set.range asInt :=
  ⟨countsOf x,funext fun i ↦ Int.toNat_of_nonneg (hx i)⟩

theorem qMass_sum (t : ι → ℝ≥0) : HasSum (qMass t) 1 := by
  apply (asInt_injective.hasSum_iff (fun x h ↦ ?_)).mp
  · simpa only [Function.comp_def,qMass_asInt] using poissonWeight_hasSum t
  · exact (show qMass t x = 0 from ite_eq_right (fun hx ↦ h (asInt_range x hx)))

theorem qC_norm (t : ι → ℝ≥0) (x : ι → ℤ) : ‖qC t x‖ = qMass t x := by
  rw [qC,Complex.norm_real,Real.norm_of_nonneg (qMass_nonneg _ _)]

theorem qC_sum (t : ι → ℝ≥0) : Summable (qC t) :=
  summable_norm_iff.mp ((qMass_sum t).summable.congr fun x ↦ (qC_norm t x).symm)

theorem pushMass_qC (φ : (ι → ℤ) → Y) (t : ι → ℝ≥0) (y : Y) :
    pushMass φ (qC t) y = ↑(pushMass φ (qMass t) y) := by
  rw [pushMass,pushMass,Complex.ofReal_tsum]
  rfl

variable [DecidableEq ι] [AddCommGroup Y] {φ : (ι → ℤ) →+ Y}

theorem qMass_box {R : ℝ} (ht : ∀ i, 0 < (t i:ℝ)) (hs : ∀ i, 4*R ≤ (t i:ℝ))
    (x) (hx : x ∈ box t R) : 0 < qMass t x := by
  rw [qMass_eq fun a ↦ (box_pos ht hs hx a).le]
  exact poissonWeight_pos ht _

omit [Fintype ι] in
theorem delta_summable {g : (ι → ℤ) → ℂ} (hg : Summable g) (i : ι) :
    Summable (delta i g) :=
  (hg.comp_injective (i := fun x ↦ x - Pi.single i 1)
    (fun _ _ h ↦ sub_left_inj.mp h)).sub hg

omit [Fintype ι] in
theorem pushMass_delta {g : (ι → ℤ) → ℂ} (hg : Summable g) (i : ι) (y : Y) :
    pushMass φ (delta i g) y = pushMass φ g (y - φ (Pi.single i 1)) - pushMass φ g y := by
  have h : Summable (fun x ↦ g (x - Pi.single i 1)) :=
    hg.comp_injective (i := fun x ↦ x - Pi.single i 1)
      (fun _ _ h ↦ sub_left_inj.mp h)
  unfold delta
  rw [pushMass_sub φ h hg,pushMass_translate]

end
end
end PolynomialVisits
