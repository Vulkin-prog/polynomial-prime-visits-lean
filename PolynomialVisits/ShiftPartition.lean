module

public import PolynomialVisits.ShiftTails
import Mathlib.Tactic.Linarith

/-! # Finite partition into shift fibers and the discarded tail -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem split_test (U : Ω → ι → ℤ) (F : Ω → ℂ) (R : ℝ) (ω : Ω) :
    F ω = (∑ w ∈ short ι R, fiberTest U F w ω) + discard U R F ω := by
  simp only [fiberTest, Set.indicator, Set.mem_ofPred, sum_ite_eq, mem_short, discard]
  split <;> split <;> simp <;> linarith

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem fiberTest.ok (hU : Measurable U) (hF : UnitTest μ F) (w : ι → ℤ) :
    UnitTest μ (fiberTest U F w) := hF.cut (measurableSet_eq_fun hU measurable_const)

theorem weightedLaw_split (hU : Measurable U) (hF : UnitTest μ F) (R : ℝ)
    {Y : Ω → ι → ℤ} (hY : Measurable Y) (x : ι → ℤ) :
    weightedLaw μ F Y x = (∑ w ∈ short ι R, weightedLaw μ (fiberTest U F w) Y x) +
      weightedLaw μ (discard U R F) Y x := by
  let s := {ω | Y ω = x}
  have hs : MeasurableSet s := measurableSet_eq_fun hY measurable_const
  have he (ω) : s.indicator F ω = (∑ w ∈ short ι R, s.indicator (fiberTest U F w) ω) +
      s.indicator (discard U R F) ω := by
    by_cases h : ω ∈ s
    · simpa only [Set.indicator_of_mem h] using split_test U F R ω
    · simp [h]
  have hi (w) (_ : w ∈ short ι R) := (fiberTest.ok hU hF w).int.indicator hs
  unfold weightedLaw
  change (∫ ω, s.indicator F ω ∂μ) = _
  simp_rw [he]
  rw [integral_add (integrable_finsetSum _ hi) ((hF.discarded hU R).int.indicator hs),
    integral_finsetSum _ hi]

omit [IsProbabilityMeasure μ] [DecidableEq ι] [Fintype ι] in
theorem fiberTest.translated (Y : Ω → ι → ℤ) (x w : ι → ℤ) :
    weightedLaw μ (fiberTest U F w) (Y + U) x =
      weightedLaw μ (fiberTest U F w) Y (x-w) := by
  unfold fiberTest weightedLaw
  congr 1
  funext ω
  by_cases he : U ω = w
  · simp [Set.indicator, Pi.add_apply, he, eq_sub_iff_add_eq]
  · simp [Set.indicator, he]

omit [IsProbabilityMeasure μ] in
theorem ShiftMoment.split_mean {C : ℝ} (hm : ShiftMoment μ U C) (hU : Measurable U)
    (hF : UnitTest μ F) (R : ℝ) (a : ι) :
    meanShift μ F U a =
      (∑ w ∈ short ι R, (∫ ω, fiberTest U F w ω ∂μ) * (w a : ℂ)) +
      meanShift μ (discard U R F) U a := by
  have he (ω) : F ω * (U ω a : ℂ) =
      (∑ w ∈ short ι R, fiberTest U F w ω * (w a : ℂ)) + discard U R F ω * (U ω a : ℂ) := by
    conv => lhs;rw [split_test U F R ω, add_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun w _ ↦ ?_
    by_cases h : U ω = w <;> simp [h, fiberTest, Set.indicator]
  have hi (w) (_ : w ∈ short ι R) :=
    ((hm.coord_int hU a).bdd_mul (fiberTest.ok hU hF w).1 (fiberTest.ok hU hF w).2)
  have he' (w : ι → ℤ) :
      (fun ω ↦ fiberTest U F w ω * (U ω a : ℂ)) =
        (fun ω ↦ fiberTest U F w ω * (w a : ℂ)) := by
    funext ω
    by_cases h : U ω = w <;> simp [h, fiberTest, Set.indicator]
  simp_rw [he'] at hi
  have hd := hF.discarded hU R
  unfold meanShift
  simp_rw [he]
  rw [integral_add (integrable_finsetSum _ hi) ((hm.coord_int hU a).bdd_mul hd.1 hd.2),
    integral_finsetSum _ hi]
  simp_rw [integral_mul_const]

omit [IsProbabilityMeasure μ] in
theorem ShiftMoment.split_correction {C : ℝ} (hm : ShiftMoment μ U C) (hU : Measurable U)
    (hF : UnitTest μ F) (R : ℝ) (t : ι → ℝ≥0) (x : ι → ℤ) :
    correction t (meanShift μ F U) x =
      (∑ w ∈ short ι R, (∫ ω, fiberTest U F w ω ∂μ) * correction t (fun a ↦ w a) x) +
      correction t (meanShift μ (discard U R F) U) x := by
  unfold correction
  simp_rw [hm.split_mean hU hF R, add_mul, sum_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [sum_comm]

theorem Counts.split_core (hY : ∀ a, Measurable (N a j)) {C : ℝ} (hm : ShiftMoment μ U C)
    (hU : Measurable U) (hF : UnitTest μ F) {x : ι → ℤ}
    (hx : x ∈ box (fun a ↦ r a j) (δ * j)) :
    atomR (fun a ↦ r a j) (liftN N j + U) (liftN N j) μ F U x =
      core μ r N F U δ j x + atomR (fun a ↦ r a j) (liftN N j + U)
        (liftN N j) μ (discard U (δ * j) F) U x := by
  have hy := liftN_measurable hY
  unfold atomR
  rw [weightedLaw_split hU hF (δ * j) (hy.add hU), weightedLaw_split hU hF (δ * j) hy,
    hm.split_correction hU hF (δ * j), core, ite_eq_left hx]
  simp_rw [fiberTest.translated, fiberError, sum_sub_distrib]
  ring

variable {t : ι → ℝ≥0} {X Y : Ω → ι → ℤ} {C R : ℝ}

theorem Variation.correction_bound {v : ι → ℂ} (hv : ∀ a, ‖v a‖ ≤ C)
    (hq : Variation (qC t) 1) : Variation (correction t v) (Fintype.card ι * (C * 2)) := by
  have h (a : ι) (_ : a ∈ (univ : Finset ι)) :
      Variation (fun x ↦ v a * delta a (qC t) x) (C * 2) := by
    have hu := ((hq.comp (u := fun x : ι → ℤ ↦ x - Pi.single a 1) sub_left_injective).sub hq).scale (v a)
    exact hu.mono (by linarith [hv a])
  change Variation (fun x ↦ ∑ i, v i * delta i (qC t) x) _
  simpa only [sum_const, nsmul_eq_mul, card_univ] using
    (Variation.sum (s := univ) (g := fun a x ↦ v a * delta a (qC t) x)
      (C := fun _ ↦ C * 2) h)

theorem ShiftMoment.discard_error (hm : ShiftMoment μ U C) (hU : Measurable U)
    (hF : UnitTest μ F) (hR : 0 < R) (hX : Measurable X) (hY : Measurable Y)
    (hq : Variation (qC t) 1) :
    Variation (atomR t X Y μ (discard U R F) U)
      (2 * (1 + Fintype.card ι) * (C / R^4)) := by
  have hi := (hF.discarded hU R).int
  have hx := (weightedLaw_variation hi hX).mono (hm.discard_mass hU hF hR)
  have hy := (weightedLaw_variation hi hY).mono (hm.discard_mass hU hF hR)
  exact ((hx.sub hy).sub (Variation.correction_bound (hm.discard_coord hU hF hR) hq)).mono
    (by exact le_of_eq (by ring))

omit [DecidableEq ι] in
theorem Counts.qC_variation (hn : Counts μ r N L M) (hj : j ∈ Icc L M)
    (hy : ∀ a, Measurable (N a j)) :
    Variation (qC (fun a ↦ r a j)) 1 := by
  rw [hn.poisson_law hj]
  simpa using weightedLaw_variation (integrable_const (μ := μ) (1:ℂ)) (liftN_measurable hy)

end
end
end PolynomialVisits
