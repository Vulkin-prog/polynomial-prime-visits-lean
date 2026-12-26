module

public import PolynomialVisits.IdealMertens
public import PolynomialVisits.PrimeLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing prime ideals of residue degree greater than one -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
  {p q n : ℕ} {I J : Ideal (𝓞 K)}

def degreeOne (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  ((overPrime K p).filter (fun I ↦ I.inertiaDeg ℤ = 1)).card

theorem fiber_error (K : Type*) [Field K] [NumberField K] (hp : p.Prime) :
    |(degreeOne K p:ℝ) * (p:ℝ)⁻¹ - W absNorm (overPrime K p)| ≤
      Module.finrank ℤ (𝓞 K) * ((p:ℝ)⁻¹)^2 := by
  let V := overPrime K p
  let S := V.filter (fun I ↦ I.inertiaDeg ℤ = 1)
  have he : (degreeOne K p:ℝ) * (p:ℝ)⁻¹ = ∑ _ ∈ S, (p:ℝ)⁻¹ := by
    rw [sum_const,nsmul_eq_mul]
    rfl
  have ht := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (card_overPrime K hp)) (sq_nonneg ((p:ℝ)⁻¹))
  refine le_trans ?_ ht
  rw [he, W]
  unfold S
  rw [sum_filter,←sum_sub_distrib,← nsmul_eq_mul,←sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I hi ↦ ?_)
  split_ifs with h
  · rw [w,overPrime_norm hi,h,pow_one,sub_self,abs_zero]
    exact sq_nonneg _
  rw [zero_sub,abs_neg,abs_of_nonneg (w_nonneg _ _),w,overPrime_norm hi,inv_pow]
  have h₂ : 2 ≤ I.inertiaDeg ℤ := by have := inertia_pos hi; omega
  have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right hp.pos h₂)

theorem degreeOne_mertens (K : Type*) [Field K] [NumberField K] : PrimeLaw (degreeOne K) 1 := by
  obtain ⟨B,hB⟩ := through_mertens K
  let d := Module.finrank ℤ (𝓞 K)
  refine ⟨d + B,fun y hy ↦ ?_⟩
  rw [Nat.cast_one,one_mul,←sub_add_sub_cancel (primeMass _ _)
    (W absNorm (through K ⌊y⌋₊))]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hB y hy))
  rw [primeMass,W,through_sum,←sum_sub_distrib]
  have ht := mul_le_mul_of_nonneg_left (square_primes_le ⌊y⌋₊) (Nat.cast_nonneg (α := ℝ) d)
  rw [mul_one,mul_sum] at ht
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp ↦
    fiber_error K (Nat.mem_primesLE.mp hp).2).trans ht)

end
end
end PolynomialVisits.IdealSums
