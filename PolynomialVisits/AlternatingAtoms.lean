module

public import PolynomialVisits.ParityIndices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The alternating central frequency for any number of factors -/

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

def index (d j : ℕ) := 2*(d*j/2)+j%2

def observedSign (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W : ℕ → ℂ) (σ : ℕ → ℕ → Bool)
    (d j : ℕ) :=
  2*√(2*π*d)*√(j:ℝ)*(atom E Z W σ j false (index d j)).re

def predicted (m B : ℝ) (j : ℕ) := m + (-1:ℝ)^j*B

def Alternating (r : ℕ → ℝ) (m B C : ℝ) (n : ℕ) :=
  ∑ j ∈ Icc 1 n, (r j - predicted m B j)^2 / (j:ℝ) ≤ C

variable {d : ℕ} {m C : ℝ}

theorem index_near (d j : ℕ) : |(index d j:ℝ)-(d:ℝ)*j| ≤ 1 := by
  have hh : |(index d j:ℤ)-(d:ℤ)*j| ≤ 1 := by
    rw [abs_le,←Nat.cast_mul]
    unfold index;omega
  exact_mod_cast hh

theorem index_parity (d j : ℕ) : parity (index d j) = ((-1:ℝ)^j:ℝ) := by
  have hh : (-1:ℝ)^index d j = (-1:ℝ)^j := by
    rw [parity_power (j := index d j) (r := j%2) (by unfold index;omega),parity_power (j := j) rfl]
  unfold parity
  exact_mod_cast hh

theorem predict_le (hm : |m| ≤ 1) (hb : |B| ≤ 1) (j : ℕ) : |predicted m B j| ≤ 2 := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  linarith

theorem coefficient_re (W f : ℕ → ℂ) (d j : ℕ) :
    (coefficient E W f false (index d j)).re =
      predicted (complexMean E W).re (complexMean E f).re j / 2 := by
  rw [coefficient,splitWeight,index_parity]
  unfold predicted
  generalize (-1:ℝ)^j = y
  simp [sign]

def attenuation (d j : ℕ) :=
  exp (-(((index d j:ℝ) - (d:ℝ)*j)^2) / (2*d*j))

theorem attenuation_near (hd : 1 ≤ d) (hj : 1 ≤ j) :
    |attenuation d j-1| ≤ 1/(2*(j:ℝ)) := by
  have he : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  have hp : 0 < (d:ℝ) := zero_lt_one.trans_le he
  have ht : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  let y := ((index d j:ℝ)-(d:ℝ)*j)^2
  have hy : 0 ≤ y := sq_nonneg _
  have hx : y ≤ 1 := by
    unfold y;rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (index_near ..) 2).trans_eq (by simp)
  have hc : y/(2*d*j) ≤ 1/(2*(j:ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  change |exp (-y/(2*d*j))-1| ≤ _
  rw [neg_div,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))))]
  linarith [add_one_le_exp (-(y/(2*d*j)))]

theorem sign_identity (hd : 1 ≤ d) (j : ℕ) :
    observedSign E Z W σ d j - predicted (complexMean E W).re (complexMean E f).re j =
      2*√(2*π*d)*(peakError E Z W f σ d j false (index d j)).re +
      predicted (complexMean E W).re (complexMean E f).re j * (attenuation d j-1) := by
  have hp : 0 < d := hd
  have hh : 0 < √(2*π*d) := by positivity
  simp only [observedSign,peakError,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,
    coefficient_re,gaussian,attenuation]
  field_simp
  ring

theorem sign_point (hd : 1 ≤ d) (hj : 1 ≤ j) (hW : ∀ a ∈ E, ‖W a‖ ≤ 1) (hf : ∀ a ∈ E, ‖f a‖ ≤ 1)
    (he : ‖peakError E Z W f σ d j false (index d j)‖ ≤ t) :
    (observedSign E Z W σ d j - predicted (complexMean E W).re (complexMean E f).re j)^2 ≤
      2*(2*√(2*π*d))^2*t^2 + 2/(j:ℝ)^2 := by
  have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hu := predict_le ((Complex.abs_re_le_norm _).trans (mean_le hW))
    ((Complex.abs_re_le_norm _).trans (mean_le hf)) j
  have ha := mul_le_mul hu (attenuation_near hd hj) (abs_nonneg _) (by norm_num)
  rw [show (2:ℝ)*(1/(2*j)) = 1/j by field_simp,←abs_mul] at ha
  have hb := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans he)
    (show 0 ≤ 2*√(2*π*d) by positivity)
  rw [sign_identity hd,←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ..).trans (c := 2*√(2*π*d)*t + 1/(j:ℝ)) ?_) 2).trans ?_
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*√(2*π*d))]
    exact add_le_add hb ha
  rw [show (2:ℝ)/j^2 = 2*(1/j)^2 by ring]
  nlinarith only [sq_nonneg (2*√(2*π*d)*t - 1/(j:ℝ))]

end Signs

end
end
end PolynomialVisits
