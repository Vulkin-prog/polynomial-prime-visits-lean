module

public import PolynomialVisits.ProjectionCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The maximum, gradient and tail estimates at all scales, including bounded times -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {t : ι → ℝ≥0} {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {j H B : ℝ} {k w : κ → ℤ} {n : ℕ}
variable {b : ι → ℝ} {D : ℝ}

/-- Rates of the form `bᵢj + O(D)`. -/
structure LinearRange (b : ι → ℝ) (t : ι → ℝ≥0) (j B D : ℝ) : Prop where
  start : 1 ≤ j
  pos : 0 ≤ D
  slope : ∀ i, 1 ≤ b i
  bound : ∀ i, b i ≤ B
  close : ∀ i, |(t i:ℝ)-b i*j| ≤ D

omit [Fintype ι] in
theorem LinearRange.upper (h : LinearRange b t j B D) (i : ι) : (t i:ℝ) ≤ (B+D)*j := by
  have hj := h.start
  linarith [(abs_le.mp (h.close i)).2,mul_le_mul_of_nonneg_right (h.bound i)
    (by linarith : 0 ≤ j), mul_le_mul_of_nonneg_left hj h.pos]

omit [Fintype ι] in
theorem LinearRange.lower (h : LinearRange b t j B D) (hj : 2*D ≤ j) (i : ι) :
    (1/2)*j ≤ (t i:ℝ) := by
  linarith [(abs_le.mp (h.close i)).1,mul_le_mul_of_nonneg_right (h.slope i)
    (by linarith [h.start] : 0 ≤ j)]

theorem pushed_le_one {Y : Type*} (φ : (ι → ℤ) → Y) (t : ι → ℝ≥0) (y : Y) :
    pushMass φ (qMass t) y ≤ 1 := by
  have hh := pushMass_sum φ (qMass_sum t).summable
  exact (hh.summable.le_tsum y (fun b _ ↦ pushMass_nonneg _ (qMass_nonneg t) b)).trans_eq
    (hh.tsum_eq.trans (qMass_sum t).tsum_eq)

def peakPrice (r d n : ℕ) (H D : ℝ) :=
  max ((√(2*D))^d) (maxPrice r n H)

def lipPrice (r d n : ℕ) (B D : ℝ) :=
  max ((√(2*D))^d * √(2*D)) (n * gradientMax r n (1/2) (B+D))

theorem Lifts.uniform_max (hl : Lifts φ l) (h : LinearRange b t j B D) (k : κ → ℤ) :
    √j ^ Fintype.card κ * pushMass φ (qMass t) k ≤
      peakPrice (Fintype.card ι) (Fintype.card κ) (liftSize l) (1/2) D := by
  rcases le_total j (2*D) with hj|hj
  · exact le_max_of_le_left ((mul_le_of_le_one_right (by positivity)
      (pushed_le_one _ _ _)).trans (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hj) _))
  exact le_max_of_le_right (hl.pcmax (by norm_num) h.start (h.lower hj) k)

omit [DecidableEq κ] in
theorem one_le_norm_int_vec (hw : w ≠ 0) : 1 ≤ ‖w‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  refine le_trans ?_ (norm_le_pi_norm w i)
  rw [Int.norm_eq_abs,← Int.cast_abs]
  have := abs_pos.mpr hi
  exact_mod_cast (show (1:ℤ) ≤ |w i| by omega)

/-- (pclip), also when some small-time parameters vanish. -/
theorem Lifts.uniform_gradient (hl : Lifts φ l) (h : LinearRange b t j B D)
    (w k : κ → ℤ) :
    √j ^ Fintype.card κ * √j *
      |pushMass φ (qMass t) (k+w) - pushMass φ (qMass t) k| ≤
      lipPrice (Fintype.card ι) (Fintype.card κ) (liftSize l) B D * ‖w‖ := by
  rcases le_total j (2*D) with hj|hj
  · by_cases hw : w = 0
    · simp [hw]
    have hn (a) := pushMass_nonneg φ (qMass_nonneg t) a
    have hu : |pushMass φ (qMass t) (k+w) - pushMass φ (qMass t) k| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [hn (k+w),pushed_le_one φ t k],
        by linarith [hn k,pushed_le_one φ t (k+w)]⟩
    refine (mul_le_of_le_one_right (by positivity) hu).trans ?_
    have he := sqrt_le_sqrt hj
    have hm := mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg _) he (Fintype.card κ))
      he (sqrt_nonneg _) (by positivity)
    exact (hm.trans (le_max_left _ _)).trans (le_mul_of_one_le_right
      (le_max_of_le_left (by positivity)) (one_le_norm_int_vec hw))
  exact (hl.pclip (by norm_num) h.start (h.lower hj) h.upper w k).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem Lifts.tilt_all (hl : Lifts φ l) (h : LinearRange b t j B D)
    {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1 / √j) (k : κ → ℤ) :
    √j ^ Fintype.card κ * pushMass φ (fun x ↦ qMass t x * exp (exponentAt t v x)) k ≤
      exp (Fintype.card ι * (B+D)) *
        peakPrice (Fintype.card ι) (Fintype.card κ) (liftSize l) ((1/2)*exp (-1)) D := by
  have he : √j ^ Fintype.card κ * pushMass φ (qMass (changed t v)) k ≤
      peakPrice (Fintype.card ι) (Fintype.card κ) (liftSize l) ((1/2)*exp (-1)) D := by
    rcases le_total j (2*D) with hj|hj
    · exact le_max_of_le_left ((mul_le_of_le_one_right (by positivity)
        (pushed_le_one _ _ _)).trans (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hj) _))
    apply le_max_of_le_right
    refine hl.pcmax (by positivity) h.start ?_ k
    intro i
    have hz : 1 ≤ √j := by simpa using sqrt_le_sqrt h.start
    have hx := (hv i).trans (one_div_le_one_div_of_le zero_lt_one hz)
    rw [div_one] at hx
    rw [mul_right_comm]
    exact mul_le_mul (h.lower hj i) (exp_le_exp.mpr (abs_le.mp hx).1) (exp_pos _).le
      (t i).coe_nonneg
  have ha := exp_le_exp.mpr (tilt_uniform h.start h.upper hv)
  simp_rw [tilt_eq]
  rw [pushMass,tsum_mul_left,mul_left_comm]
  exact mul_le_mul ha he (mul_nonneg (by positivity)
    (pushMass_nonneg _ (qMass_nonneg _) _)) (exp_pos _).le

def tailMaxPrice (r d n : ℕ) (B D : ℝ) :=
  exp (r * (B+D)) * peakPrice r d n ((1/2)*exp (-1)) D * exp D

variable [DecidableEq ι]

omit [Fintype κ] [DecidableEq κ] in
theorem realImage_mul (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (j : ℝ) :
    realImage φ (fun i ↦ b i*j) = j • realImage φ b := by
  funext a
  rw [Pi.smul_apply,smul_eq_mul,realImage,realImage,mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- (pctail) around the fixed linear drift `j • realImage φ b`, for
all times `j ≥ 1` and with no lower bound for the individual rates at
small times. -/
theorem Lifts.pctail (hl : Lifts φ l) (h : LinearRange b t j B D) (k : κ → ℤ) :
    √j ^ Fintype.card κ * pushMass φ (qMass t) k ≤
      tailMaxPrice (Fintype.card ι) (Fintype.card κ) (liftSize l) B D *
      exp (-(‖toRealVec k - j • realImage φ b‖ / (projectionSize φ * √j))) := by
  have hj : 0 < j := lt_of_lt_of_le zero_lt_one h.start
  have hz : 1 ≤ √j := by simpa using sqrt_le_sqrt h.start
  have hp := projectionSize_pos φ
  have hd := realImage_dist φ h.pos h.close
  rw [realImage_mul] at hd
  let m := realImage φ (fun i ↦ t i)
  have he : ‖toRealVec k - j • realImage φ b‖ / (projectionSize φ * √j) ≤
      ‖toRealVec k - m‖ / (projectionSize φ * √j) + D := by
    rw [add_comm, ← sub_le_iff_le_add, ← sub_div,div_le_iff₀ (by positivity)]
    have hh := dist_triangle (toRealVec k) m (j • realImage φ b)
    simp only [dist_eq_norm] at hh
    have hu := le_mul_of_one_le_right (mul_nonneg h.pos hp.le) hz
    change ‖m - j • realImage φ b‖ ≤ _ at hd
    linarith
  obtain ⟨v,hv,heq⟩ := maximizing_tilt φ t hj k
  have hh := hl.tilt_all h hv k
  rw [heq, ← mul_assoc] at hh
  rw [exp_neg,← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
    (mul_nonneg (by positivity) (pushMass_nonneg φ (qMass_nonneg t) k))).trans ?_
  rw [exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le

end
end
end PolynomialVisits
