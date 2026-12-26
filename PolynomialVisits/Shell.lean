module

public import PolynomialVisits.ShiftPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Variation away from the central Poisson box -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}

variable {R C D : ℝ} {Y X : Ω → ι → ℤ} {t : ι → ℝ≥0}

/-- The radius in the tail bound is half the radius of the central box. -/
def far (t : ι → ℝ≥0) (R : ℝ) (Y : Ω → ι → ℤ) := {ω | Y ω ∉ box t (R/2)}

def outside (t : ι → ℝ≥0) (R : ℝ) : Set (ι → ℤ) := {x | x ∉ box t R}

omit [IsProbabilityMeasure μ] in
theorem far_meas (hY : Measurable Y) : MeasurableSet (far t R Y) :=
  hY (Set.to_countable {x | x ∉ box t (R/2)}).measurableSet

theorem box_add {x : ι → ℤ} (hx : x ∈ box t (R/2))
    (hw : (length₁ w : ℝ) ≤ R/2) : x+w ∈ box t R := by
  refine mem_box.mpr fun a ↦ ?_
  have hh := abs_le.mp (mem_box.mp hx a)
  have he := abs_le.mp ((coord_le_length w a).trans hw)
  rw [Pi.add_apply, Int.cast_add, abs_le]
  constructor <;> linarith

omit [DecidableEq ι] in
theorem outer_variation {s : Set Ω} (hs : MeasurableSet s) (hY : Measurable Y)
    (hF : UnitTest μ F) (Z : Set (ι → ℤ)) (u : (ι → ℤ) → ι → ℤ)
    (hu : Function.Injective u) (he : ∀ ω x, x ∈ Z → Y ω = u x → ω ∈ s) :
    Variation (Z.indicator (fun x ↦ weightedLaw μ F Y (u x))) (μ.real s) := by
  have hc : (Z.indicator (fun x ↦ weightedLaw μ F Y (u x))) =
      Z.indicator (fun x ↦ weightedLaw μ (s.indicator F) Y (u x)) := by
    funext x
    by_cases hz : x ∈ Z
    · simp only [Set.indicator_of_mem hz, weightedLaw]
      congr 1
      funext ω
      by_cases h : Y ω = u x
      · simp [Set.indicator, h, he ω x hz h]
      · simp [Set.indicator, h]
    · simp [hz]
  rw [hc]
  refine (((weightedLaw_variation (hF.cut hs).int hY).comp hu).restrict Z).mono ?_
  rw [← integral_indicator_one hs]
  apply integral_mono_ae (hF.cut hs).int.norm ((integrable_const (1:ℝ)).indicator hs)
  filter_upwards [hF.2] with ω hw
  by_cases h : ω ∈ s <;> simp [h, hw]

theorem outer_law (hY : Measurable Y) (hF : UnitTest μ F) (hR : 0 ≤ R) :
    Variation ((outside t R).indicator (weightedLaw μ F Y)) (μ.real (far t R Y)) := by
  refine outer_variation (far_meas hY) hY hF _ id Function.injective_id ?_
  intro ω x hx he hy
  have h := box_add (w := 0) hy (by simp [length₁]; positivity)
  exact hx (by simpa [he] using h)

theorem outer_shift (hY : Measurable Y) (hU : Measurable U) (hF : UnitTest μ F) :
    Variation ((outside t R).indicator (weightedLaw μ F (Y + U)))
      (μ.real (far t R Y) + μ.real {ω | R/2 < (length₁ (U ω) : ℝ)}) := by
  let s := {ω | R/2 < (length₁ (U ω) : ℝ)}
  have hs : MeasurableSet s := hU (Set.to_countable {w | R/2 < (length₁ w : ℝ)}).measurableSet
  refine Variation.mono (outer_variation ((far_meas hY).union hs) (hY.add hU) hF _
    id Function.injective_id ?_) (measureReal_union_le _ _)
  intro ω x hx he
  by_cases hh : ω ∈ s
  · exact Or.inr hh
  · left
    intro hy
    change Y ω + U ω = x at he
    have hu : (length₁ (U ω) : ℝ) ≤ R/2 := le_of_not_gt hh
    exact hx (he ▸ box_add hy hu)

theorem outer_delta (hY : Measurable Y) (he : qC t = weightedLaw μ (fun _ ↦ 1) Y)
    (hR : 2 ≤ R) (a : ι) :
    Variation ((outside t R).indicator (delta a (qC t))) (2 * μ.real (far t R Y)) := by
  have hv := outer_law (t := t) hY (one_test μ) (show 0 ≤ R by linarith)
  have hh := outer_variation (far_meas (t := t) (R := R) hY) hY (one_test μ) (outside t R)
    (fun x ↦ x - Pi.single a 1) sub_left_injective (by
      intro ω x hx he hy
      have hw : (length₁ (Pi.single a 1 : ι → ℤ) : ℝ) ≤ R/2 := by
        simpa [length₁, Pi.single_apply, apply_ite Int.natAbs] using
          (show (1:ℝ) ≤ R/2 by linarith)
      have hu := box_add hy hw
      rw [he, sub_add_cancel] at hu
      exact hx hu)
  rw [he, two_mul]
  convert hh.sub hv using 1
  funext x
  by_cases h : x ∈ outside t R <;> simp [h,delta]

theorem outer_correction (hY : Measurable Y) (he : qC t = weightedLaw μ (fun _ ↦ 1) Y)
    (hR : 2 ≤ R) {v : ι → ℂ} (hv : ∀ a, ‖v a‖ ≤ C) :
    Variation ((outside t R).indicator (correction t v))
      (Fintype.card ι * (C * (2 * μ.real (far t R Y)))) := by
  let g (a : ι) (x : ι → ℤ) := v a * (outside t R).indicator (delta a (qC t)) x
  have hh (a : ι) (_ : a ∈ (univ : Finset ι)) :
      Variation (g a) (C * (2 * μ.real (far t R Y))) :=
    ((outer_delta hY he hR a).scale (v a)).mono
      (mul_le_mul_of_nonneg_right (hv a) (by positivity))
  rw [show (outside t R).indicator (correction t v) = (fun x ↦ ∑ a, g a x) by
    funext x
    by_cases h : x ∈ outside t R <;> simp [h,g,correction]]
  simpa only [sum_const, nsmul_eq_mul, card_univ] using
    (Variation.sum (s := univ) (g := g) (C := fun _ ↦ C * (2 * μ.real (far t R Y))) hh)

omit [DecidableEq ι] in
theorem ShiftMoment.discard_prob (hm : ShiftMoment μ U C) (hU : Measurable U) (hR : 0 < R) :
    μ.real {ω | R < (length₁ (U ω) : ℝ)} ≤ C / R^4 := by
  have hs : MeasurableSet {ω | R < (length₁ (U ω) : ℝ)} :=
    hU (Set.to_countable {w | R < (length₁ w : ℝ)}).measurableSet
  rw [← integral_indicator_one hs]
  refine le_trans (le_of_eq ?_) (hm.discard_mass hU (one_test μ) hR)
  congr 1
  funext ω
  by_cases hh : R < (length₁ (U ω) : ℝ) <;> simp [discard, Set.indicator, hh]

theorem outer_atom (hY : Measurable Y) (he : qC t = weightedLaw μ (fun _ ↦ 1) Y)
    (hR : 2 ≤ R) (hm : ShiftMoment μ U C) (hU : Measurable U) (hF : UnitTest μ F) :
    Variation ((outside t R).indicator (atomR t (Y+U) Y μ F U))
      ((2 + 2 * Fintype.card ι * C) * μ.real (far t R Y) + C / (R/2)^4) := by
  have hp := hm.discard_prob hU (show 0 < R/2 by linarith)
  have hz := (outer_shift (t := t) hY hU hF).mono (add_le_add le_rfl hp)
  have hy := outer_law (t := t) hY hF (show 0 ≤ R by linarith)
  have hc := outer_correction hY he hR (hm.coord hU hF)
  have ht := ((hz.sub hy).sub hc).mono (D :=
    (2 + 2 * Fintype.card ι * C) * μ.real (far t R Y) + C / (R/2)^4) (by exact le_of_eq (by ring))
  convert ht using 1
  funext x
  by_cases h : x ∈ outside t R <;> simp [h, atomR]

def rareCost (d : ℕ) (C R E P : ℝ) :=
  2 * E + ((2 + 2 * d * C) * P + (18 + 2 * d) * C / R^4)

theorem Counts.rare (hn : Counts μ r N L M) (hj : j ∈ Icc L M)
    (hy : ∀ a, Measurable (N a j)) (hx : Measurable X)
    (hr : 2 ≤ δ * j) (hm : ShiftMoment μ U C) (hU : Measurable U) (hF : UnitTest μ F) :
    Variation (fun x ↦ atomR (fun a ↦ r a j) X (liftN N j) μ F U x -
      core μ r N F U δ j x)
      (rareCost (Fintype.card ι) C (δ * j)
        (μ.real {ω | X ω ≠ liftN N j ω + U ω})
        (μ.real (far (fun a ↦ r a j) (δ * j) (liftN N j)))) := by
  let t (a : ι) := r a j
  let Y := liftN N j
  let R := δ * j
  have hp : 0 < R := lt_of_lt_of_le (by norm_num) hr
  have hY := liftN_measurable hy
  have hx' := weightedLaw_mismatch hF hx (hY.add hU)
  have he := outer_atom hY (hn.poisson_law hj) hr hm hU hF
  have hi := (hm.discard_error hU hF hp (hY.add hU) hY (hn.qC_variation hj hy)).restrict
    (box t R : Set (ι → ℤ))
  refine Variation.mono ?_ (show 2 * μ.real {ω | X ω ≠ (Y + U) ω} +
    (((2 + 2 * Fintype.card ι * C) * μ.real (far t R Y) + C / (R/2)^4) +
      (2 * (1 + Fintype.card ι) * (C / R^4))) ≤
        rareCost (Fintype.card ι) C R (μ.real {ω | X ω ≠ Y ω + U ω}) (μ.real (far t R Y)) from ?_)
  · convert hx'.add (he.add hi) using 1
    funext x
    change atomR t X Y μ F U x - core μ r N F U δ j x =
      weightedLaw μ F X x - weightedLaw μ F (Y + U) x +
        ((outside t R).indicator (atomR t (Y+U) Y μ F U) x +
          (box t R : Set (ι → ℤ)).indicator (atomR t (Y+U) Y μ (discard U R F) U) x)
    have hh : atomR t X Y μ F U x =
        weightedLaw μ F X x - weightedLaw μ F (Y + U) x + atomR t (Y+U) Y μ F U x := by
      unfold atomR
      ring
    rw [hh]
    by_cases h : x ∈ box t R
    · have hnot : x ∉ outside t R := fun he ↦ he h
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem h,
        show atomR t (Y+U) Y μ F U x = _ from Counts.split_core hy hm hU hF (δ := δ) (r := r) h]
      ring
    · have ho : x ∈ outside t R := h
      rw [Set.indicator_of_mem ho, Set.indicator_of_notMem h, core, ite_eq_right h]
      ring
  · simp only [Pi.add_apply, rareCost, div_pow]
    exact le_of_eq (by ring)

end
end
end PolynomialVisits
