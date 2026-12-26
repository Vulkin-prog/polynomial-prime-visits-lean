module

public import PolynomialVisits.ShiftCell
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two terms on a single shift fiber -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}

def squareSeries := ∑' n : ℕ, 1 / (n:ℝ)^2

theorem squareSeries_nonneg : 0 ≤ squareSeries := tsum_nonneg fun _ ↦ by positivity

theorem squareSeries_bound (s : Finset ℕ) : ∑ j ∈ s, 1 / (j:ℝ)^2 ≤ squareSeries :=
  (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum s (fun _ _ ↦ by positivity)

theorem errorSq_scale {κ : Type*} (T : Finset κ) (p : κ → ℝ) (g : κ → ℂ) (z : ℂ) :
    errorSq T p (fun x ↦ z * g x) = ‖z‖^2 * errorSq T p g := by
  simp only [errorSq, norm_mul, mul_pow, mul_div_assoc, mul_sum]

omit [DecidableEq ι] in
theorem qMass_nonneg (t : ι → ℝ≥0) (x : ι → ℤ) : 0 ≤ qMass t x := by
  unfold qMass extendCounts
  split
  · exact prod_nonneg (fun a _ ↦ by unfold mass; positivity)
  · exact le_rfl

def admissibleTimes (L M : ℕ) (δ : ℝ) (w : ι → ℤ) :=
  (Icc L M).filter (fun j : ℕ ↦ (length₁ w : ℝ) ≤ δ * j)

def boxCost (r : ι → ℕ → ℝ≥0) (δ : ℝ) (j : ℕ) (g : (ι → ℤ) → ℂ) :=
  errorSq (box (fun a ↦ r a j) (δ * j)) (qMass (fun a ↦ r a j)) g

theorem boxCost_nonneg (r : ι → ℕ → ℝ≥0) (δ : ℝ) (j : ℕ) (g : (ι → ℤ) → ℂ) :
    0 ≤ boxCost r δ j g :=
  sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (qMass_nonneg _ _)

def slopeCost (δ : ℝ) (h : ℕ) :=
  2 * (8 * (1 / (4 * δ)) + 24) * (8 * h + 3 * (1 / (4 * δ)) * squareSeries)

theorem slopeCost_nonneg (hδ : 0 < δ) (h : ℕ) : 0 ≤ slopeCost δ h := by
  have := squareSeries_nonneg
  unfold slopeCost
  positivity

theorem Counts.fiber_bound (hn : Counts μ r N L M)
    (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h) (hU : Measurable U) (hF : UnitTest μ F)
    (hδ : 0 < δ) (hs : ∀ j ∈ Icc L M, ∀ b, 4 * (δ * j) ≤ (r b j : ℝ)) (w : ι → ℤ) :
    ∑ j ∈ admissibleTimes L M δ w, boxCost r δ j (fiberError μ r N F U w j) ≤
      slopeCost δ h * (8 ^ length₁ w * μ.real {ω | U ω = w}) := by
  let J := admissibleTimes L M δ w
  let g := fiberTest U F w
  let c := ∫ ω, g ω ∂μ
  let P := μ.real {ω | U ω = w}
  let B := 1 / (4 * δ)
  let D := 8 ^ length₁ w * (8 * B + 24)
  let e (j) := translatedError (fun a ↦ r a j) (δ * j) (centered μ N g j) w
  have hm := measurableSet_eq_fun hU (measurable_const (a := w))
  have hg : UnitTest μ g := hF.cut hm
  have hc : ‖c‖ ^ 2 ≤ P := hF.mass_sq hm
  have hh : (∫ ω, ‖g ω‖^2 ∂μ) ≤ P := hF.second_cut hm
  have hd : 0 ≤ D := by unfold D B; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hu : 0 ≤ P := measureReal_nonneg
  have hf : ∑ j ∈ J, e j ≤ D * (8 * h * P) := by
    refine (hn.first_differences ht hg.sq hδ hs w).trans ?_
    unfold D B
    rw [mul_assoc (8 ^ length₁ w) (8 * (1 / (4 * δ)) + 24)]
    gcongr
  have hj (j) (hj : j ∈ J) :
      boxCost r δ j (fiberError μ r N F U w j) ≤
      2 * (e j + (P * 3 * D * B) * (1 / (j:ℝ)^2)) := by
    obtain ⟨hl,hw⟩ := mem_filter.mp hj
    have hp : (0 : ℝ) < j := by exact_mod_cast ht.start.trans (mem_Icc.mp hl).1
    unfold boxCost
    rw [show fiberError μ r N F U w j = _ from funext (hn.fiberError_eq hl hU hF w)]
    refine (errorSq_add (fun x _ ↦ qMass_nonneg _ x) _ _).trans ?_
    rw [errorSq_scale]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine add_le_add (le_refl _) ?_
    have hq := second_order hδ hp (hs j hl) hw
    refine (mul_le_mul hc hq (boxCost_nonneg r δ j _) hu).trans_eq ?_
    unfold D B
    ring
  refine (sum_le_sum hj).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf
    (mul_le_mul_of_nonneg_left (squareSeries_bound J) (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold D B P slopeCost
  ring

end
end
end PolynomialVisits
