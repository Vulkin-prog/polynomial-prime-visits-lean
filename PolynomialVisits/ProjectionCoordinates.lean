module

public import PolynomialVisits.ProjectedGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real extension of an integer lattice map and its coordinate tilts -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {t : ι → ℝ≥0} {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {j H B : ℝ} {k w : κ → ℤ} {n : ℕ}

variable [DecidableEq ι]

def realImage (φ : (ι → ℤ) →+ (κ → ℤ)) (u : ι → ℝ) (b : κ) :=
  ∑ i, u i * (φ (stepAt i) b:ℝ)

def toRealVec (x : κ → ℤ) : κ → ℝ := fun b ↦ (x b:ℝ)

def projectionSize (φ : (ι → ℤ) →+ (κ → ℤ)) :=
  1 + ∑ i, ‖φ (stepAt i)‖

omit [DecidableEq κ] in
theorem projectionSize_pos (φ : (ι → ℤ) →+ (κ → ℤ)) : 0 < projectionSize φ :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ ↦ norm_nonneg _)

omit [Fintype κ] [DecidableEq κ] in
theorem realImage_int (φ : (ι → ℤ) →+ (κ → ℤ)) (x : ι → ℤ) :
    realImage φ (toRealVec x) = toRealVec (φ x) := by
  have he : x = ∑ i, x i • stepAt i := by
    funext a
    rw [Finset.sum_apply,sum_eq_single a]
    · simp [stepAt]
    · intro i _ h
      rw [Pi.smul_apply,stepAt,Pi.single_eq_of_ne (Ne.symm h),smul_zero]
    · simp
  funext b
  unfold realImage toRealVec
  conv_rhs => rw [he,map_sum,Finset.sum_apply,Int.cast_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [map_zsmul,Pi.smul_apply,smul_eq_mul,Int.cast_mul]

omit [DecidableEq κ] in
theorem realImage_dist (φ : (ι → ℤ) →+ (κ → ℤ)) {u v : ι → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (hu : ∀ i, |u i - v i| ≤ D) :
    ‖realImage φ u - realImage φ v‖ ≤ D * projectionSize φ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hd (projectionSize_pos _).le)).mpr fun b ↦ ?_
  rw [Pi.sub_apply,Real.norm_eq_abs,realImage,realImage,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold projectionSize
  rw [mul_add,mul_sum]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sub_mul,abs_mul]
  exact mul_le_mul (hu i) (by simpa only [Int.norm_eq_abs] using norm_le_pi_norm (φ (stepAt i)) b)
    (abs_nonneg _) hd

def axisTilt (φ : (ι → ℤ) →+ (κ → ℤ)) (b : κ) (s : ℝ) (i : ι) :=
  s * (φ (stepAt i) b:ℝ)

omit [DecidableEq κ] in
theorem axisTilt_bound (φ : (ι → ℤ) →+ (κ → ℤ)) (b : κ) {s : ℝ} (hj : 0 < j)
    (hs : |s| ≤ 1 / (projectionSize φ * √j)) (i : ι) :
    |axisTilt φ b s i| ≤ 1 / √j := by
  have hp := projectionSize_pos φ
  have hm : |(φ (stepAt i) b:ℝ)| ≤ projectionSize φ := by
    rw [← Int.norm_eq_abs]
    exact (norm_le_pi_norm _ b).trans ((single_le_sum (f := fun a ↦ ‖φ (stepAt a)‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
  rw [axisTilt,abs_mul]
  refine (mul_le_mul hs hm (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

omit [Fintype κ] [DecidableEq κ] in
theorem exponent_axis (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (b : κ) (s : ℝ)
    (x : ι → ℤ) : exponentAt t (axisTilt φ b s) x =
      s * ((φ x b:ℝ) - realImage φ (fun i ↦ t i) b) := by
  have he : (φ x b:ℝ) = realImage φ (toRealVec x) b := (congrFun (realImage_int φ x) b).symm
  rw [he,realImage,realImage,← sum_sub_distrib,mul_sum,exponentAt]
  exact sum_congr rfl fun i _ ↦ by unfold axisTilt toRealVec; ring

omit [Fintype κ] [DecidableEq κ] in
theorem pushMass_axis (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (b : κ) (s : ℝ)
    (k : κ → ℤ) :
    pushMass φ (fun x ↦ qMass t x * exp (exponentAt t (axisTilt φ b s) x)) k =
      pushMass φ (qMass t) k * exp (s * ((k b:ℝ) - realImage φ (fun i ↦ t i) b)) := by
  rw [pushMass,pushMass,← tsum_mul_right]
  exact tsum_congr fun x ↦ by rw [exponent_axis,show φ x.val = k from x.property]

omit [DecidableEq κ] in
theorem maximizing_tilt (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0)
    (hj : 0 < j) (k : κ → ℤ) :
    ∃ v : ι → ℝ, (∀ i, |v i| ≤ 1 / √j) ∧
      pushMass φ (fun x ↦ qMass t x * exp (exponentAt t v x)) k =
        pushMass φ (qMass t) k *
          exp (‖toRealVec k - realImage φ (fun i ↦ t i)‖ / (projectionSize φ * √j)) := by
  let z := toRealVec k - realImage φ (fun i ↦ t i)
  let a := projectionSize φ * √j
  have hp := projectionSize_pos φ
  have ha : 0 < a := by unfold a; positivity
  cases isEmpty_or_nonempty κ with
  | inl he =>
    have hz : toRealVec k - realImage φ (fun i ↦ t i) = 0 := Subsingleton.elim _ _
    exact ⟨0,fun _ ↦ by simp [le_of_lt (by positivity : 0 < √j)],by simp [hz,exponentAt]⟩
  | inr he =>
    obtain ⟨b,_,hmax⟩ := exists_max_image univ (fun b ↦ ‖z b‖) univ_nonempty
    have hz : ‖z‖ = |z b| := by
      rw [← Real.norm_eq_abs]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        hmax i (mem_univ i)) (norm_le_pi_norm z b)
    have hs : ∃ s : ℝ, |s| ≤ 1 / a ∧ s * z b = ‖z‖ / a := by
      rw [hz]
      rcases le_total 0 (z b) with h|h
      · exact ⟨1/a,(abs_of_pos (by positivity)).le,by rw [abs_of_nonneg h]; ring⟩
      exact ⟨-(1/a),by rw [abs_neg,abs_of_pos (by positivity)],
        by rw [abs_of_nonpos h]; ring⟩
    obtain ⟨s,h₁,h₂⟩ := hs
    refine ⟨axisTilt φ b s,axisTilt_bound φ b hj h₁,?_⟩
    rw [pushMass_axis]
    exact congrArg (fun x ↦ pushMass φ (qMass t) k * exp x) h₂

/-- (pctail) about the exact image of the means. -/
theorem Lifts.tails (hl : Lifts φ l) (hh : 0 < H) (hj : 1 ≤ j)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (hu : ∀ i, (t i:ℝ) ≤ B*j)
    (k : κ → ℤ) :
    √j ^ Fintype.card κ * pushMass φ (qMass t) k *
      exp (‖toRealVec k - realImage φ (fun i ↦ t i)‖ / (projectionSize φ * √j)) ≤
      tiltedMax (Fintype.card ι) (liftSize l) H B := by
  obtain ⟨v,hv,he⟩ := maximizing_tilt φ t (by linarith : 0 < j) k
  rw [mul_assoc, ← he]
  exact (hl.tilted_max hh hj ht hu hv k).2

end
end
end PolynomialVisits
