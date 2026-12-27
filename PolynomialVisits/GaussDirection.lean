module

public import PolynomialVisits.QuadraticTail
public import PolynomialVisits.MomentVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A directional tilt on the full lattice, including the origin -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Matching
open Real
variable {κ : Type*} [Fintype κ] {w v t s : ℝ}

theorem tilt_to (x : κ → ℝ) (hs : 0 ≤ s) :
    ∃ y : κ → ℝ, ‖y‖ ≤ s ∧ x ⬝ᵥ y = s * euclid x := by
  rcases (euclid_nonneg x).eq_or_lt with h|h
  · exact ⟨0,by simpa using hs,by rw [dotProduct_zero,←h,mul_zero]⟩
  refine ⟨fun i ↦ s * x i / euclid x,?_,?_⟩
  · refine (pi_norm_le_iff_of_nonneg hs).mpr fun i ↦ ?_
    have he : |x i| ≤ euclid x := by
      rw [←sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (single_le_sum (f := fun i ↦ x i ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ i))
    rw [Real.norm_eq_abs,abs_div,abs_of_pos h,abs_mul,abs_of_nonneg hs,div_le_iff₀ h]
    exact mul_le_mul_of_nonneg_left he hs
  rw [dotProduct]
  simp only [←mul_div_assoc,mul_left_comm _ s,←sq]
  simp only [div_eq_mul_inv]
  rw [←sum_mul,←mul_sum,←euclid_sq]
  field_simp

theorem bernstein_direction (hw : 0 < w) (hv : 0 ≤ v) (ht : 0 < t) (x : κ → ℝ) :
    ∃ z : κ → ℝ, ‖z‖ ≤ w ∧
      v*t*‖z‖^2 - x ⬝ᵥ z ≤ -(bernstein w v/2*min ((euclid x)^2/t) (euclid x)) := by
  let y := euclid x
  have hy : 0 ≤ y := euclid_nonneg x
  have hb := bernstein_pos hw hv
  let θ := bernstein w v * min (y/t) 1
  have hh : 0 ≤ θ := mul_nonneg hb.le (le_min (by positivity) zero_le_one)
  have he : θ ≤ w := (mul_le_of_le_one_right hb.le (min_le_right ..)).trans (min_le_left ..)
  have h₁ : v*bernstein w v ≤ 1/2 := by
    have hu := (le_div_iff₀ (by positivity : 0 < 2*(v+1))).mp
      (show bernstein w v ≤ 1/(2*(v+1)) from min_le_right ..)
    linarith
  have h₂ : θ*t ≤ bernstein w v*y := by
    calc
      _ = bernstein w v*(min (y/t) 1*t) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp (min_le_left ..)) hb.le
  have h₃ : v*θ^2*t ≤ θ*y/2 := by
    have he' : v*(θ*t) ≤ y/2 := by
      linarith [mul_le_mul_of_nonneg_left h₂ hv,mul_le_mul_of_nonneg_right h₁ hy]
    linarith [mul_le_mul_of_nonneg_left he' hh]
  have h₄ : θ*y = bernstein w v * min (y^2/t) y := by
    unfold θ
    rw [mul_assoc,min_mul_of_nonneg _ _ hy,one_mul,div_mul_eq_mul_div,←sq]
  obtain ⟨z,hz,hz'⟩ := tilt_to x hh
  refine ⟨z,hz.trans he,?_⟩
  rw [hz']
  have hu := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) (mul_nonneg hv ht.le)
  change v*t*‖z‖^2 - θ*y ≤ -(bernstein w v/2*min (y^2/t) y)
  linarith only [hu,h₃,h₄]

end Matching

end
end
end PolynomialVisits
