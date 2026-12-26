module

public import PolynomialVisits.TiltGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All translations of the projected lattice distribution -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {t : ι → ℝ≥0} {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {j H B : ℝ} {k w : κ → ℤ} {n : ℕ}

variable {G : Type*} [AddCommGroup G] {f : G → ℝ} {M C : ℝ} {v : G}

theorem shift_multiple (hm : 0 ≤ M) (h : ∀ k, M * |f (k-v) - f k| ≤ C) (n : ℤ) (k : G) :
    M * |f (k+n • v) - f k| ≤ n.natAbs * C := by
  have hp (m : ℕ) (y : G) : M * |f (y + m • v) - f y| ≤ m*C := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he := h (y+m • v+v)
      rw [add_sub_cancel_right, abs_sub_comm] at he
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ,add_mul,one_mul,add_comm ((m:ℝ)*C)]
      refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (f (y+m • v)) _) hm).trans ?_
      rw [mul_add]
      exact add_le_add he ih
  rcases n with n|n
  · simpa using hp n k
  · have hh := hp (n+1) (k- (n+1) • v)
    rw [sub_add_cancel, abs_sub_comm] at hh
    rw [Int.natAbs_negSucc,Int.negSucc_eq,← Nat.cast_succ,neg_smul,← sub_eq_add_neg]
    simpa only [natCast_zsmul] using hh

theorem shift_sum_bound (hm : 0 ≤ M) (u : ι → G)
    (h : ∀ i k, M * |f (k-u i) - f k| ≤ C) (a : ι → ℤ) (k : G) :
    M * |f (k + ∑ i, a i • u i) - f k| ≤ length₁ a * C := by
  unfold length₁
  generalize (univ : Finset ι) = S
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,add_comm (a i • u i),← add_assoc, Nat.cast_add,add_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (f (k + ∑ i ∈ s, a i • u i)) _) hm).trans ?_
    rw [mul_add]
    exact add_le_add (shift_multiple hm (h i) _ _) ih

omit [DecidableEq κ] in
theorem lift_length (l : κ → ι → ℤ) (w : κ → ℤ) :
    (length₁ (liftVector l w):ℝ) ≤ liftSize l * ‖w‖ := by
  have hl (i : ι) : |(liftVector l w i:ℝ)| ≤ ∑ b, |(w b:ℝ)| * |(l b i:ℝ)| := by
    rw [liftVector, Finset.sum_apply,Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun b _ ↦ ?_)
    rw [Pi.smul_apply,smul_eq_mul,Int.cast_mul,abs_mul]
  have he (z : ι → ℤ) : (length₁ z:ℝ) = ∑ i, |(z i:ℝ)| := by
    simp only [length₁,Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs]
  rw [he,liftSize,Nat.cast_sum,sum_mul]
  refine (sum_le_sum (s := univ) (fun i _ ↦ hl i)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ ↦ ?_
  rw [← mul_sum, ← he,mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa only [Int.norm_eq_abs] using norm_le_pi_norm w b)
    (Nat.cast_nonneg _)

theorem Lifts.translate_bound [DecidableEq ι] (hl : Lifts φ l) (hm : 0 ≤ M) (hc : 0 ≤ C)
    {p : (κ → ℤ) → ℝ}
    (h : ∀ (i : ι) (k : κ → ℤ), M * |p (k-φ (stepAt i)) - p k| ≤ C)
    (w k : κ → ℤ) : M * |p (k+w) - p k| ≤ liftSize l * C * ‖w‖ := by
  have he (x : ι → ℤ) : ∑ i, x i • φ (stepAt i) = φ x := by
    rw [show (fun i ↦ x i • φ (stepAt i)) = fun i ↦ φ (x i • stepAt i) by
      exact funext fun _ ↦ (map_zsmul _ _ _).symm, ← map_sum]
    congr 1
    funext a
    rw [Finset.sum_apply,sum_eq_single a]
    · simp [stepAt]
    · intro i _ h
      rw [Pi.smul_apply,stepAt,Pi.single_eq_of_ne (Ne.symm h),smul_zero]
    · simp
  have h₀ := shift_sum_bound hm (fun i ↦ φ (stepAt i)) h (liftVector l w) k
  rw [he,hl.map] at h₀
  exact h₀.trans ((mul_le_mul_of_nonneg_right (lift_length l w) hc).trans_eq (by ring))

/-- (pclip) in the sup norm on the image. -/
theorem Lifts.pclip (hl : Lifts φ l) (hh : 0 < H) (hj : 1 ≤ j)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (hu : ∀ i, (t i:ℝ) ≤ B*j)
    (w k : κ → ℤ) :
    √j ^ Fintype.card κ * √j *
      |pushMass φ (qMass t) (k+w) - pushMass φ (qMass t) k| ≤
      liftSize l * gradientMax (Fintype.card ι) (liftSize l) H B * ‖w‖ := by
  classical
  exact hl.translate_bound (by positivity) (by unfold gradientMax tiltedMax maxPrice; positivity)
    (hl.column_lipschitz hh hj ht hu) w k

end
end
end PolynomialVisits
