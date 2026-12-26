module

public import PolynomialVisits.Unweighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local errors tested on arbitrary moving levels -/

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

def errorSeries := ∑' j : ℕ, 1 / (j:ℝ) ^ ((1:ℝ)+1/2)

theorem series_estimate (J : Finset ℕ) :
    ∑ j ∈ J, 1 / (j:ℝ) ^ ((1:ℝ)+1/2) ≤ errorSeries :=
  (summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 1+1/2)).sum_le_tsum J
    (fun _ _ ↦ by positivity)

theorem scale_one {d j : ℕ} (hj : 0 < j) : 1 ≤ atomScale d j := by
  apply one_le_pow₀
  simpa using sqrt_le_sqrt (by exact_mod_cast hj : 1 ≤ (j:ℝ))

theorem scale_pos_time {d j : ℕ} (hj : 0 < j) : 0 < atomScale d j :=
  zero_lt_one.trans_le (scale_one hj)

theorem scale_error {d j : ℕ} (hd : 0 < d) (hj : 0 < j) {z : ℂ}
    (hu : atomScale d j * √j * ‖z‖ ≤ C) :
    atomScale d j * ‖z‖^2 ≤ C^2 * (1 / (j:ℝ) ^ ((1:ℝ)+1/2)) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hw : 0 < atomScale d j := scale_pos_time hj
  have hh : √j ≤ atomScale d j := by
    have hh : 1 ≤ √j := by simpa using sqrt_le_sqrt (by exact_mod_cast hj : 1 ≤ (j:ℝ))
    simpa only [pow_one,atomScale] using pow_le_pow_right₀ hh hd
  rw [rpow_add hj',rpow_one,← sqrt_eq_rpow,mul_one_div,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu 2)
  rw [mul_pow,mul_pow,sq_sqrt hj'.le]
  have hu' := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ atomScale d j * ‖z‖^2 * j by positivity)
  linarith only [hu']

theorem scaled_sum {d : ℕ} (hd : 0 < d) (hj : ∀ j ∈ J, 0 < j)
    {g : ℕ → ℂ} (hu : ∀ j ∈ J, atomScale d j * √j * ‖g j‖ ≤ C) :
    ∑ j ∈ J, atomScale d j * ‖g j‖^2 ≤ C^2 * errorSeries := by
  refine (sum_le_sum (s := J) fun j h ↦ scale_error hd (hj j h) (hu j h)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (series_estimate J) (sq_nonneg _)

theorem sum_norm_add {X : Type*} (w : X → ℝ) {S : Finset X} (hw : ∀ x ∈ S, 0 ≤ w x)
    {g g₁ g₂ : X → ℂ} (he : ∀ x ∈ S, g x = g₁ x + g₂ x)
    (h₁ : ∑ x ∈ S, w x * ‖g₁ x‖^2 ≤ C) (h₂ : ∑ x ∈ S, w x * ‖g₂ x‖^2 ≤ D) :
    ∑ x ∈ S, w x * ‖g x‖^2 ≤ 2 * (C + D) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  rw [he x hx,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw x hx)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (g₁ x) (g₂ x)) 2,
    sq_nonneg (‖g₁ x‖-‖g₂ x‖)]

def driftPrice (φ : (ι → ℤ) →+ (κ → ℤ)) (C K : ℝ) := C * K * projectionSize φ

theorem correction_summable (t : ι → ℝ≥0) (v : ι → ℂ) : Summable (correction t v) :=
  summable_sum (f := fun i x ↦ v i * delta i (qC t) x) fun _ _ ↦
    (delta_summable (qC_sum _) _).mul_left _

theorem PoissonBounds.correction (h : PoissonBounds φ B E K)
    {t : ι → ℝ≥0} (hr : LinearRange b t j B E) {v : ι → ℂ} (hc : 0 ≤ C)
    (hv : ∀ i, ‖v i‖ ≤ C) (k : κ → ℤ) :
    atomScale (Fintype.card κ) j * √j *
      ‖pushMass φ (PolynomialVisits.correction t v) k‖ ≤ driftPrice φ C K := by
  let W := atomScale (Fintype.card κ) j * √j
  have hw : 0 ≤ W := mul_nonneg (atomScale_nonneg _ _) (sqrt_nonneg _)
  have hk := h.positive
  have hh (i : ι) : W * ‖pushMass φ (delta i (qC t)) k‖ ≤ K * ‖φ (stepAt i)‖ := by
    rw [pushMass_delta (qC_sum _),pushMass_qC,pushMass_qC,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    simpa only [norm_neg,sub_eq_add_neg,stepAt,W,atomScale] using h.gradient hr (-(φ (stepAt i))) k
  have hg (i : ι) (_ : i ∈ (univ : Finset ι)) :
      W * ‖pushMass φ (fun x ↦ v i * delta i (qC t) x) k‖ ≤ C*K*‖φ (stepAt i)‖ := by
    rw [pushMass_scale,norm_mul,mul_left_comm W, mul_assoc C K]
    exact mul_le_mul (hv i) (hh i) (mul_nonneg hw (norm_nonneg _)) hc
  unfold PolynomialVisits.correction
  rw [pushMass_sum_finset φ (g := fun i x ↦ v i * delta i (qC t) x)
    (fun i _ ↦ (delta_summable (qC_sum _) _).mul_left _)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hg).trans ?_
  rw [← mul_sum,driftPrice,projectionSize]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

end
end
end PolynomialVisits
