module

public import PolynomialVisits.FourthPoisson
public import PolynomialVisits.CostInequalities
public import PolynomialVisits.SteinBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integrable envelope for both projected differences -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E P K : ℝ} {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}
  {Y : Type*} [AddCommGroup Y] {φ : (ι → ℤ) →+ Y} {W : ℕ → ℝ}
variable {u : ℕ → ι → ℝ≥0} {i : ι} {x : ι → ℤ}
  {a b : ℕ → (ι → ℤ) → ℂ}

def radiusSq (t : ι → ℝ≥0) (x : ι → ℤ) := ∑ i, ((x i:ℝ) - t i)^2

omit [DecidableEq ι] in
theorem radiusSq_nonneg (t : ι → ℝ≥0) (x : ι → ℤ) : 0 ≤ radiusSq t x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq ι] in
theorem radiusSq_coord (t : ι → ℝ≥0) (x : ι → ℤ) (i : ι) :
    ((x i:ℝ) - t i)^2 ≤ radiusSq t x :=
  single_le_sum (f := fun a ↦ ((x a:ℝ) - t a)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)

/-- A positive majorant for the centered law, with mass two. -/
def envelope (μ : Measure Ω) (Z : Ω → ι → ℤ) (u : ι → ℝ≥0) (x : ι → ℤ) :=
  μ.real {ω | Z ω = x} + qMass u x

variable {X : Ω → ι → ℤ} {s t : ι → ℝ≥0} {F₄ : ℝ}

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem envelope_nonneg (μ : Measure Ω) (X : Ω → ι → ℤ) (s : ι → ℝ≥0) (x : ι → ℤ) :
    0 ≤ envelope μ X s x := add_nonneg measureReal_nonneg (qMass_nonneg _ _)

omit [DecidableEq ι] in
theorem deviation_bound (hF : UnitTest μ F) (hZ : Measurable (Z j))
    (u : ℕ → ι → ℝ≥0) (x : ι → ℤ) :
    ‖deviation μ Z u F j x‖ ≤ envelope μ (Z j) (u j) x := by
  refine (norm_sub_le _ _).trans (add_le_add (hF.cell_bound hZ x) ?_)
  rw [norm_mul,qC_norm]
  exact mul_le_of_le_one_left (qMass_nonneg _ _) hF.mean

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem negative_atom (hx : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i)
    (x : ι → ℤ) (he : x ∉ Set.range asInt) : μ.real {ω | X ω = x} = 0 := by
  have h₀ : ∀ᵐ ω ∂μ, X ω ≠ x := by
    filter_upwards [hx] with ω hw
    intro hh
    exact he (asInt_range x (hh ▸ hw))
  have h₁ : μ {ω | X ω = x} = 0 := by simpa only [ne_eq,not_not] using ae_iff.mp h₀
  rw [measureReal_def,h₁, ENNReal.toReal_zero]

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem extend_total (h : MassOne (lawGrid μ X))
    (hx : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i) :
    HasSum (fun x ↦ μ.real {ω | X ω = x}) 1 := by
  exact (asInt_injective.hasSum_iff (negative_atom hx)).mp h.total

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem envelope_total (h : MassOne (lawGrid μ X))
    (hx : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i) (s : ι → ℝ≥0) :
    HasSum (envelope μ X s) 2 := by
  rw [show (2:ℝ)=1+1 by norm_num]
  exact (extend_total h hx).add (qMass_sum s)

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem integer_fourth {p : (ι → ℤ) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hz : ∀ x ∉ Set.range asInt, p x = 0)
    (h : Fourth (fun z ↦ p (asInt z)) (fun i ↦ t i) j F₄)
    (T : Finset (ι → ℤ)) :
    ∑ x ∈ T, p x * radiusSq t x ^ 2 ≤ F₄ * (j:ℝ)^2 := by
  let f (z : ι → ℕ) := p (asInt z) * distanceSq (fun i ↦ t i) z ^ 2
  have hs : Summable f := summable_of_sum_le
    (fun z ↦ mul_nonneg (hp _) (sq_nonneg _)) h
  have hh : HasSum (fun x ↦ p x * radiusSq t x ^ 2) (∑' z, f z) := by
    apply (asInt_injective.hasSum_iff (fun x he ↦ by simp [hz x he])).mp
    refine hs.hasSum.congr_fun fun z ↦ ?_
    simp [f,radiusSq,distanceSq,asInt]
  exact ((hh.summable.sum_le_tsum T fun x _ ↦ mul_nonneg (hp x) (sq_nonneg _)).trans_eq
    hh.tsum_eq).trans (hs.tsum_le_of_sum_le h)

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem envelope_fourth (hx : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i)
    (hf : Fourth (lawGrid μ X) (fun i ↦ t i) j F₄)
    (hs : Fourth (poissonWeight s) (fun i ↦ t i) j C) (T : Finset (ι → ℤ)) :
    ∑ x ∈ T, envelope μ X s x * radiusSq t x ^ 2 ≤ (F₄+C) * (j:ℝ)^2 := by
  have hg (x : ι → ℤ) (he : x ∉ Set.range asInt) : qMass s x = 0 :=
    ite_eq_right (fun ha ↦ he (asInt_range x ha))
  simp only [envelope,add_mul,sum_add_distrib]
  exact add_le_add (integer_fourth (p := fun x ↦ μ.real {ω | X ω = x})
    (fun _ ↦ measureReal_nonneg) (negative_atom hx) hf T)
    (integer_fourth (qMass_nonneg s) hg (by simpa only [qMass_asInt] using hs) T)

omit [DecidableEq ι] [AddCommGroup Y] in
theorem push_probability (φ : (ι → ℤ) → Y) (hx : Measurable X) (y : Y) :
    pushMass φ (fun x ↦ μ.real {ω | X ω = x}) y = μ.real {ω | φ (X ω) = y} := by
  have hh := pushMass_law φ hx (integrable_const (1:ℂ) (μ := μ)) y
  have h₁ : weightedLaw μ (fun _ ↦ 1) X = fun x ↦ ↑(μ.real {ω | X ω = x}) :=
    funext (one_cell hx)
  have hm : MeasurableSet {ω | (φ ∘ X) ω = y} :=
    hx (Set.to_countable {x | φ x = y}).measurableSet
  rw [h₁, pushMass, ← Complex.ofReal_tsum,weightedLaw,integral_indicator hm,
    setIntegral_const,Complex.real_smul,mul_one,Complex.ofReal_inj] at hh
  exact hh

omit [DecidableEq ι] in
theorem envelope_peak (h : MassOne (lawGrid μ X))
    (hx : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i) (hm : Measurable X)
    (hp : ∀ y, W j * μ.real {ω | φ (X ω) = y} ≤ P)
    (hk : ∀ y, W j * pushMass φ (qMass s) y ≤ K) (y : Y) :
    W j * pushMass φ (envelope μ X s) y ≤ P+K := by
  unfold envelope
  rw [pushMass_add φ (extend_total h hx).summable (qMass_sum s).summable,
    push_probability φ hm, mul_add]
  exact add_le_add (hp _) (hk _)

/-- At the comparison means we use the same unweighted atom estimate.
Only a fourth moment of the actual counts, centered at the model rates,
is required to control the two tails. -/
structure SteinInputs (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (u : ℕ → ι → ℝ≥0)
    (Z : ℕ → Ω → ι → ℤ) (J : Finset ℕ) (φ : (ι → ℤ) →+ Y)
    (W : ℕ → ℝ) (K F₄ : ℝ) : Prop where
  positive : ∀ j ∈ J, ∀ᵐ ω ∂μ, ∀ i, 0 ≤ Z j ω i
  prob : ∀ j ∈ J, MassOne (lawGrid μ (Z j))
  fourth : ∀ j ∈ J, Fourth (lawGrid μ (Z j)) (fun i ↦ r i j) j F₄
  ref : ∀ j ∈ J, ∀ y, W j * pushMass φ (qMass (u j)) y ≤ K

def momentPrice (d : ℕ) (B E F₄ : ℝ) :=
  F₄ + fourthPrice d E (fourthPoissonPrice d (B+E))

variable (H : Joint μ r N U Z L M h J δ B C D) (A : Atoms μ r Z J φ W P K)
  (V : NearRates r u J δ E)

variable (I : SteinInputs μ r u Z J φ W K F₄)

include H V I in
omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem Joint.moment_bound (hj : j ∈ J) (T : Finset (ι → ℤ)) :
    ∑ x ∈ T, envelope μ (Z j) (u j) x * radiusSq (fun i ↦ r i j) x ^ 2 ≤
      momentPrice (Fintype.card ι) B E F₄ * (j:ℝ)^2 := by
  have ht : 1 ≤ (j:ℝ) := by exact_mod_cast H.time hj
  have hu (i : ι) : (u j i:ℝ) ≤ (B+E)*j := by
    linarith [(abs_le.mp (V.close j hj i)).2,H.upper j hj i,
      mul_le_mul_of_nonneg_left ht V.nonneg]
  have hv := poisson_fourth ht (add_nonneg H.pos.le V.nonneg) hu
  have hq := (poisson_matched (u j)).toMassOne
  exact envelope_fourth (I.positive j hj) (I.fourth j hj)
    (hv.shift hq ht (V.close j hj)) T

end
end
end PolynomialVisits
