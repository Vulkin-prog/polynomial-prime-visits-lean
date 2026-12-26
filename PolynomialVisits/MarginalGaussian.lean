module

public import PolynomialVisits.MovingLevels
public import PolynomialVisits.LocalGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform summed error for the normal approximation at all model times -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {κ : Type*} [Fintype κ] {φ : (ι → ℤ) →+ (κ → ℤ)}
  {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ} {m : ℕ → ι → ℝ≥0}
  {b : ι → ℝ} {C D B E P K A : ℝ} {k : κ → ℤ}
variable {S : Finset ℕ} {R B₀ : ℝ} {a : ℕ → κ → ℤ}
variable [DecidableEq κ] {lift : κ → ι → ℤ} {L₀ : ℕ}

def inverseScale (d j : ℕ) := 1 / atomScale d j

theorem inverseScale_pos {j d : ℕ} (hj : 0 < j) : 0 < inverseScale d j :=
  div_pos zero_lt_one (scale_pos_time hj)

theorem weight_positive {j d : ℕ} (hj : 0 < j) : 0 < visitWeight d j :=
  div_pos zero_lt_one (mul_pos (scale_pos_time hj) (visitMass_pos d hj))

theorem weight_smaller {j d : ℕ} (hj : 0 < j) : visitWeight d j ≤ inverseScale d j :=
  one_div_le_one_div_of_le (scale_pos_time hj)
    (le_mul_of_one_le_right (atomScale_nonneg _ _) (visitMass_one d hj))

theorem normal_sum {d : ℕ} (hd : 0 < d) (hs : ∀ j ∈ S, 0 < j)
    {g : ℕ → ℂ} (hg : ∀ j ∈ S, √j * ‖g j‖ ≤ C) :
    ∑ j ∈ S, inverseScale d j * ‖g j‖^2 ≤ C^2 * errorSeries := by
  refine le_trans (le_of_eq ?_) (scaled_sum hd hs
    (g := fun j ↦ g j / (atomScale d j:ℂ)) (C := C) ?_)
  · refine sum_congr rfl fun j hj ↦ ?_
    have hp := scale_pos_time (d := d) (hs j hj)
    rw [inverseScale,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
    field_simp
  · intro j hj
    have hp := scale_pos_time (d := d) (hs j hj)
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
      mul_comm (atomScale _ _) _,mul_assoc,mul_div_cancel₀ _ hp.ne']
    exact hg j hj

def gaussianGap (μ : Measure Ω) (N : ι → ℕ → Ω → ℕ) (b : ι → ℝ)
    (φ : (ι → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :=
  ((atomScale (Fintype.card κ) j * hitProb μ (modelAt φ N j) k - normalProfile φ b j k:ℝ):ℂ)

theorem Observations.gaussian_sum (O : Observations μ r N L₀ M S b B₀ E)
    (hd : 0 < Fintype.card κ) (hl : Lifts φ lift) (a : ℕ → κ → ℤ) :
    ∑ j ∈ S, inverseScale (Fintype.card κ) j * ‖gaussianGap μ N b φ j (a j)‖^2 ≤
      (gaussianPrice φ lift B₀ E)^2 * errorSeries := by
  refine normal_sum hd (fun _ hj ↦ O.positive_time hj) fun j hj ↦ ?_
  rw [gaussianGap,O.law hj φ,Complex.norm_real,Real.norm_eq_abs]
  exact hl.local_gaussian (O.linear j hj) (a j)

theorem weighted_sum {d : ℕ} (hs : ∀ j ∈ S, 0 < j) {g : ℕ → ℂ}
    (hg : ∑ j ∈ S, inverseScale d j * ‖g j‖^2 ≤ C) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    ∑ j ∈ S, visitWeight d j * ‖c * g j‖^2 ≤ C := by
  refine le_trans (sum_le_sum fun j hj ↦ ?_) hg
  rw [norm_mul]
  exact mul_le_mul (weight_smaller (hs j hj)) (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) hc) _) (sq_nonneg _) (inverseScale_pos (hs j hj)).le

end
end
end PolynomialVisits
