module

public import PolynomialVisits.DeviationEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the flux error and the contribution from changing the Stein parameter -/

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

def annulus (t : ι → ℝ≥0) (R : ℝ) : Finset (ι → ℤ) := box t (R/2) \ box t (R/2/2/2)

def ringBudget (d h : ℕ) (δ B C E : ℝ) :=
  2 * (mainFactor d C E ^ 2 * (2 * d * (1-geom B (δ/8))⁻¹) + errorBudget d h δ C E)

def changeBudget (d h : ℕ) (δ C E : ℝ) :=
  2 * (mainFactor d C E ^ 2 * squareSeries + errorBudget d h δ C E)

variable (H : Joint μ r N U Z L M h J δ B C D) (A : Atoms μ r Z J φ W P K)
  (V : NearRates r u J δ E)

include H in
theorem Joint.outer_finite (hj : j ∈ J) {T : Finset (ι → ℤ)}
    (hs : ∀ x ∈ T, x ∉ box (fun i ↦ r i j) (δ*j/2/2/2)) :
    ∑ x ∈ T, qMass (fun i ↦ r i j) x ≤
      2 * Fintype.card ι * (geom B (δ/8) ^ j)^2 := by
  let t (i : ι) := r i j
  let R := δ / 8 * j
  have hd := H.radius
  have hh := outer_law (t := t) (liftN_measurable (H.measN j hj)) (one_test μ)
    (show 0 ≤ R by unfold R; positivity) T
  have he (x) (hx : x ∈ T) : x ∈ outside t R := by
    change x ∉ box (fun i ↦ r i j) (δ/8*j)
    rw [show δ/8*j = δ*j/2/2/2 by ring]
    exact hs x hx
  refine le_trans (le_of_eq ?_) (hh.trans (H.model.poisson_far (H.times hj)
    (H.measN j hj) H.pos (by positivity) (H.upper j hj)))
  apply sum_congr rfl
  intro x hx
  rw [Set.indicator_of_mem (he x hx), ← H.model.poisson_law (H.times hj),qC_norm]

include H V in
theorem Joint.subset_cost (hF : UnitTest μ F) (hj : j ∈ J)
    (a : ℕ → (ι → ℤ) → ℂ) {T : Finset (ι → ℤ)}
    (hs : T ⊆ box (fun i ↦ r i j) (δ*j)) :
    errorSq T (qMass (fun i ↦ r i j)) (adjusted μ r N U u F a j) ≤
      2 * (mainFactor (Fintype.card ι) C E ^ 2 * (∑ x ∈ T, qMass (fun i ↦ r i j) x)
        + boxCost r δ j (shiftedError μ r u F a j)) := by
  unfold adjusted
  refine (errorSq_add (fun x _ ↦ qMass_nonneg _ x) _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ (qError_mono hs)) (by norm_num))
  rw [errorSq, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have hp := qMass_box (H.positive hj) (H.small j (H.times hj)) x (hs hx)
  rw [div_le_iff₀ hp]
  exact (pow_le_pow_left₀ (norm_nonneg _) (H.first_bound V hF hj (hs hx)) 2).trans_eq
    (by ring)

include H V in
theorem Joint.annular (hF : UnitTest μ F)
    (ha : ∑ j ∈ J, boxCost r δ j (a j) ≤ centralConstant (Fintype.card ι) h δ C) :
    ∑ j ∈ J, errorSq (annulus (fun i ↦ r i j) (δ*j))
      (qMass (fun i ↦ r i j)) (adjusted μ r N U u F a j) ≤
      ringBudget (Fintype.card ι) h δ B C E := by
  have hs (j) (hj : j ∈ J) : annulus (fun i ↦ r i j) (δ*j) ⊆ box (fun i ↦ r i j) (δ*j) :=
    fun _ hx ↦ box_mono (by linarith [V.large j hj] : δ*j/2 ≤ δ*j) (Finset.mem_sdiff.mp hx).1
  refine (sum_le_sum (s := J) (fun j hj ↦ H.subset_cost V hF hj a (hs j hj))).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (H.shifted_budget V hF ha)) (by norm_num)
  have hδ := H.radius
  have hh (j) (hj : j ∈ J) :
      ∑ x ∈ annulus (fun i ↦ r i j) (δ*j), qMass (fun i ↦ r i j) x ≤
        2 * Fintype.card ι * geom B (δ/8)^j := by
    have hu := H.outer_finite hj (T := annulus (fun i ↦ r i j) (δ*j))
      (fun _ hx ↦ (Finset.mem_sdiff.mp hx).2)
    have hg : 0 < geom B (δ/8) := exp_pos _
    have hl := pow_le_one₀ hg.le (geom_lt H.pos (by positivity : 0 < δ/8)).le (n := j)
    rw [sq] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hl)
      (by positivity))
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_sum H.pos (by positivity) _) (by positivity)

include H V in
theorem Joint.change_budget (hF : UnitTest μ F)
    (ha : ∑ j ∈ J, boxCost r δ j (a j) ≤ centralConstant (Fintype.card ι) h δ C) :
    ∑ j ∈ J, (1 / (j:ℝ)^2) * innerError r δ j (adjusted μ r N U u F a j) ≤
      changeBudget (Fintype.card ι) h δ C E := by
  have hh (j) (hj : j ∈ J) :
      1 / (j:ℝ)^2 * innerError r δ j (adjusted μ r N U u F a j) ≤
        2 * (mainFactor (Fintype.card ι) C E ^ 2 * (1 / (j:ℝ)^2) +
          boxCost r δ j (shiftedError μ r u F a j)) := by
    let T := box (fun i ↦ r i j) (δ*j/2/2)
    have ht : T ⊆ box (fun i ↦ r i j) (δ*j) :=
      box_mono (by linarith [V.large j hj])
    have hs := H.subset_cost V hF hj a ht
    have hu := qMass_sum (fun i ↦ r i j)
    have hq := (hu.summable.sum_le_tsum T (fun x _ ↦ qMass_nonneg _ x)).trans_eq hu.tsum_eq
    have hj₀ := H.time hj
    have hv (x : ℝ) (hx : 0 ≤ x) : 1 / (j:ℝ)^2 * x ≤ x :=
      mul_le_of_le_one_left hx ((div_le_iff₀ (by positivity : 0 < (j:ℝ)^2)).mpr
        (by simpa using one_le_pow₀ (by exact_mod_cast H.time hj : 1 ≤ (j:ℝ)) (n := 2)))
    have hh := mul_le_mul_of_nonneg_left hq (sq_nonneg (mainFactor (Fintype.card ι) C E))
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / (j:ℝ)^2)).trans ?_
    have hb := hv _ (boxCost_nonneg r δ j (shiftedError μ r u F a j))
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 / (j:ℝ)^2),hb]
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (squareSeries_bound J) (sq_nonneg _))
    (H.shifted_budget V hF ha)) (by norm_num)

end
end
end PolynomialVisits
