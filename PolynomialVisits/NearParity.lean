module

public import PolynomialVisits.ParityBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier profile on the critical scale about parity -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open Complex (I)

def parityPhase (b : ℝ) (j : ℕ) (t : ℝ) (k : ℕ) :=
  wave (π*k + t*((k:ℝ)-b*j)/√j)

def parityApprox (b : ℝ) (j : ℕ) (t : ℝ) :=
  Complex.exp (((b*j:ℝ):ℂ) * (wave (t/√j)-1-I*(t/√j:ℝ)))

theorem wave_pi : wave π = -1 := by rw [wave,mul_comm,Complex.exp_pi_mul_I]

theorem parity_identity (b : ℝ) (j : ℕ) (t : ℝ) (k : ℕ) :
    parityPhase b j t k = phase (π+t/√j) k * wave (-(b*j)*(t/√j)) := by
  rw [parityPhase,phase,←wave_add]
  congr 1;ring

theorem poisson_parity (b : ℝ) (j : ℕ) (t : ℝ) :
    (∑' k, (mass (b*j) k:ℂ) * (parity k * parityPhase b j t k)) = parityApprox b j t := by
  simp only [parity_identity,←mul_assoc]
  rw [tsum_mul_right]
  simp_rw [mul_assoc (G := ℂ) (↑(mass _ _)) (parity _)]
  rw [signed_poisson,parityApprox,wave_add,wave_pi,show wave (-(b*j)*(t/√j)) = Complex.exp (I*((-(b*j)*(t/√j):ℝ):ℂ)) from rfl,←Complex.exp_add]
  congr 1
  push_cast;ring

theorem parity_decay (hb : 0 ≤ b) (j : ℕ) (t : ℝ) :
    ‖parityApprox b j t‖ ≤ 1 := by
  rw [parityApprox,Complex.norm_exp,exp_le_one_iff]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
    Complex.one_re,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,wave_real]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (cos_le_one _))

theorem parity_expansion (hb : 0 ≤ b) (hj : 1 ≤ j) (t : ℝ) :
    ‖parityApprox b j t - (exp (-(b*t^2)/2):ℂ)‖ ≤ 2*b*|t|^3*exp |t| / √j := by
  let u := t/√j
  have ht : 1 ≤ √j := one_le_sqrt.mpr (Nat.one_le_cast.mpr hj)
  have he := zero_lt_one.trans_le ht
  have hu : |u| ≤ |t| := by unfold u;rw [abs_div,abs_of_pos he];exact div_le_self (abs_nonneg _) ht
  have hg : ‖Complex.exp ((-(b*t^2)/2:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_exp,Complex.ofReal_re,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  rw [Complex.ofReal_exp]
  refine (exp_difference (parity_decay hb j t) hg).trans ?_
  have hi : ((-(b*t^2)/2:ℝ):ℂ) = -((b*j:ℝ):ℂ) * (u:ℂ)^2/2 := by
    have hh : -(b*t^2)/2 = -(b*j)*u^2/2 := by
      unfold u
      rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
      have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
      field_simp
    exact_mod_cast hh
  rw [hi,show ((b*j:ℝ):ℂ)*(wave u-1-I*u) - -((b*j:ℝ):ℂ)*(u:ℂ)^2/2 =
      ((b*j:ℝ):ℂ)*(wave u-1-(I*u-(u:ℂ)^2/2)) by ring,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ b*j)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((wave_cubic u).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu)
      (by positivity))) (by positivity)) (by norm_num)) ?_
  unfold u
  rw [abs_div,abs_of_pos he,div_pow,show (√j)^3 = (j:ℝ)*√j by
    rw [pow_succ,sq_sqrt (Nat.cast_nonneg _)]]
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  exact le_of_eq (by field_simp)

theorem Carries.parity_profile (h : Carries E Z W f σ S) (hj : j ∈ S) (hj' : 1 ≤ j)
    (hb : 0 ≤ b) (hf : ∀ a ∈ E, ‖f a‖ ≤ 1) (t : ℝ) :
    ‖signedMean E Z W σ j (parityPhase b j t) -
      complexMean E f * (exp (-(b*t^2)/2):ℂ)‖ ≤
      totalError E Z W f σ b j + 2*b*|t|^3*exp |t| / √j := by
  have hh := h.profile hj b (parityPhase b j t) (fun _ ↦ (wave_norm _).le)
  rw [poisson_parity] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ (complexMean E f * parityApprox b j t) _).trans
    (add_le_add hh ?_)
  rw [←mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mean_le hf)).trans (parity_expansion hb hj' t)

end Signs

end
end
end PolynomialVisits
