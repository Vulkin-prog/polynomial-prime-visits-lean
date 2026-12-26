module

public import PolynomialVisits.Remainder
public import PolynomialVisits.PoissonComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The mean correction on the nonnegative lattice -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*}

def asInt (x : ι → ℕ) := fun i ↦ (x i : ℤ)

@[simp] theorem counts_asInt (x : ι → ℕ) : countsOf (asInt x) = x := by
  ext
  simp [countsOf,asInt]

theorem asInt_injective : Function.Injective (asInt (ι := ι)) :=
  Function.LeftInverse.injective counts_asInt

theorem asInt_bump [DecidableEq ι] (x : ι → ℕ) (i : ι) :
    asInt (bump i x) - Pi.single i 1 = asInt x := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [asInt]
  · simp [asInt, bump_other hj, hj]

variable [Fintype ι] {t : ι → ℝ≥0}

@[simp] theorem qMass_asInt (t : ι → ℝ≥0) (x : ι → ℕ) :
    qMass t (asInt x) = poissonWeight t x := by
  rw [qMass_eq (x := asInt x) (fun _ ↦ Int.natCast_nonneg _), counts_asInt]

theorem shifted_asInt [DecidableEq ι] {a : ι} (ht : 0 < (t a:ℝ)) (x : ι → ℕ) :
    qMass t (asInt x - Pi.single a 1) = poissonWeight t x * (x a / (t a:ℝ)) := by
  by_cases h : x ∈ Set.range (bump a)
  · obtain ⟨z,rfl⟩ := h
    rw [asInt_bump, qMass_asInt, bump_same, Nat.cast_add, Nat.cast_one, ← mul_div_assoc,
      weight_bump, mul_div_cancel_left₀ _ ht.ne']
  · have hx := GridMean.bump_range a x h
    have hh : ¬ (∀ i, 0 ≤ (asInt x - Pi.single a 1 : ι → ℤ) i) := by
      intro he
      simpa [asInt,hx] using he a
    rw [qMass, extendCounts, ite_eq_right hh, hx]
    simp

theorem correction_asInt [DecidableEq ι] (ht : ∀ i, 0 < (t i:ℝ)) (x : ι → ℕ) (w : ι → ℝ) :
    correction t (fun i ↦ (w i:ℂ)) (asInt x) = ↑(poissonWeight t x * tangent t w x) := by
  simp only [correction, delta, qC, shifted_asInt (ht _), qMass_asInt,
    tangent, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U X : Ω → ι → ℤ}

def lawGrid (μ : Measure Ω) (X : Ω → ι → ℤ) (x : ι → ℕ) :=
  μ.real {ω | X ω = asInt x}

def avgShift (μ : Measure Ω) (U : Ω → ι → ℤ) (a : ι) := ∫ ω, (U ω a:ℝ) ∂μ

omit [Fintype ι] in
theorem meanShift_one (μ : Measure Ω) (U : Ω → ι → ℤ) :
    meanShift μ (fun _ ↦ 1) U = fun a ↦ (avgShift μ U a:ℂ) := by
  funext a
  simp [meanShift,avgShift,← integral_complex_ofReal]

theorem weightedLaw_one (hX : Measurable X) (x : ι → ℕ) :
    weightedLaw μ (fun _ ↦ 1) X (asInt x) = (lawGrid μ X x:ℂ) := by
  have hh : MeasurableSet {ω | X ω = asInt x} := hX (measurableSet_singleton _)
  rw [weightedLaw, integral_indicator hh, setIntegral_const]
  simp [Complex.real_smul,lawGrid]

def correctedRate (t : ι → ℝ≥0) (w : ι → ℝ) (i : ι) := ((t i:ℝ) + w i).toNNReal

omit [Fintype ι] in
theorem correctedRate_eq {w : ι → ℝ} (h : ∀ i, |w i| ≤ (t i:ℝ))
    (i : ι) : (correctedRate t w i:ℝ) = t i + w i :=
  Real.coe_toNNReal _ (by linarith [(abs_le.mp (h i)).1])

omit [Fintype ι] in
theorem displacement_corrected {w : ι → ℝ} (h : ∀ i, |w i| ≤ (t i:ℝ)) :
    displacementRate t (correctedRate t w) = w := by
  ext i
  rw [displacementRate, correctedRate_eq h, add_sub_cancel_left]

theorem ShiftMoment.avg_bound [IsProbabilityMeasure μ] {D : ℝ} (hm : ShiftMoment μ U D)
    (hu : Measurable U) (i : ι) : |avgShift μ U i| ≤ D := by
  simpa [meanShift_one] using hm.coord hu (one_test μ) i

variable [DecidableEq ι] {u : ι → ℝ≥0}

theorem law_correction (ht : ∀ i, 0 < (t i:ℝ)) (hX : Measurable X)
    (he : displacementRate t u = avgShift μ U)
    (x : ι → ℕ) {f g : (ι → ℤ) → ℂ}
    (hfg : weightedLaw μ (fun _ ↦ 1) X (asInt x) - qC t (asInt x)
      - correction t (meanShift μ (fun _ ↦ 1) U) (asInt x) = f (asInt x) + g (asInt x)) :
    lawGrid μ X x - poissonWeight u x =
      ((f (asInt x)).re - tangentError t u x) + (g (asInt x)).re := by
  rw [weightedLaw_one hX, qC, qMass_asInt, meanShift_one, correction_asInt ht, ← he] at hfg
  have hh := congrArg Complex.re hfg
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hh
  unfold tangentError
  linarith

end
end
end PolynomialVisits
