module

public import PolynomialVisits.LatticeAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Chord lengths and the cubic Taylor estimate on the imaginary axis -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Complex (I)
variable {x y : ℝ} {ι : Type*}

def wave (x : ℝ) := Complex.exp (I*x)

def chord (x : ℝ) := ‖wave x - 1‖

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]
@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
@[simp] theorem wave_real (x : ℝ) : (wave x).re = cos x := by
  rw [wave,mul_comm,Complex.exp_ofReal_mul_I_re]
theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave,wave,wave,Complex.ofReal_add,mul_add,Complex.exp_add]
theorem wave_product (s : Finset ι) (f : ι → ℝ) :
    wave (∑ i ∈ s, f i) = ∏ i ∈ s, wave (f i) := by
  simp only [wave,Complex.ofReal_sum,mul_sum,Complex.exp_sum]

@[simp] theorem chord_zero : chord 0 = 0 := by simp [chord]
theorem chord_nn (x : ℝ) : 0 ≤ chord x := norm_nonneg _

theorem chord_formula (x : ℝ) : chord x = |2 * sin (x/2)| :=
  (Complex.norm_exp_I_mul_ofReal_sub_one _).trans (Real.norm_eq_abs _)

theorem chord_sq (x : ℝ) : chord x ^ 2 = 2 * (1 - cos x) := by
  rw [chord_formula,sq_abs]
  have h := cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  nlinarith [sin_sq_add_cos_sq (x/2)]

theorem chord_le (x : ℝ) : chord x ≤ |x| := by
  rw [chord_formula,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := abs_sin_le_abs (x := x/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  linarith

theorem abs_le_chord (hx : |x| ≤ π) : |x| ≤ π * chord x := by
  have hh : |x/2| ≤ π/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have h := mul_le_sin (abs_nonneg _) hh
  rw [chord_formula,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos] : |x/2| ≤ π)]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),show 2/π*(|x|/2) = |x|/π by ring] at h
  have hh' := (div_le_iff₀ pi_pos).mp h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_nonneg x]

theorem chord_add (x y : ℝ) : chord (x+y) ≤ chord x + chord y := by
  have h := norm_add_le (wave x - 1) (wave x * (wave y - 1))
  rw [norm_mul,wave_norm,one_mul,show wave x-1+wave x*(wave y-1) = wave (x+y)-1 by
    rw [wave_add]; ring] at h
  exact h

theorem chord_sum (s : Finset ι) (f : ι → ℝ) :
    chord (∑ i ∈ s, f i) ≤ ∑ i ∈ s, chord (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (chord_add _ _).trans (by gcongr)

theorem chord_int (n : ℤ) (x : ℝ) :
    chord (n*x) ≤ |(n:ℝ)| * chord x := by
  have h (m : ℕ) : chord (m*x) ≤ m * chord x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add_one,add_mul,one_mul,add_mul,one_mul]
      exact (chord_add _ _).trans (by gcongr)
  have he (y : ℝ) : chord (-y) = chord y := by simp [chord_formula,neg_div]
  cases n with
  | ofNat m => simpa using h m
  | negSucc m =>
    rw [Int.cast_negSucc,neg_mul,he,abs_neg,abs_of_nonneg (by positivity)]
    simpa using h (m+1)

/-- No smallness hypothesis. The exponential factor can be bounded once
on the dual cube. -/
theorem wave_cubic (x : ℝ) :
    ‖wave x - 1 - (I*x - (x:ℂ)^2/2)‖ ≤ |x|^3 * exp |x| := by
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (I*x) 3
  have hh : (∑ m ∈ range 3, (I*(x:ℂ))^m / (m.factorial:ℂ)) = 1 + (I*x - (x:ℂ)^2/2) := by
    norm_num [Finset.sum_range_succ,Nat.factorial, mul_pow,Complex.I_sq]
    ring
  rw [hh,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at he
  rw [sub_sub,wave]
  exact he

theorem exp_difference {z w : ℂ} {M : ℝ} (hz : ‖Complex.exp z‖ ≤ M)
    (hw : ‖Complex.exp w‖ ≤ M) :
    ‖Complex.exp z - Complex.exp w‖ ≤ 2*M * ‖z-w‖ := by
  have hm := (norm_nonneg _).trans hw
  rcases le_total ‖z-w‖ 1 with h|h
  · rw [show Complex.exp z - Complex.exp w = Complex.exp w * (Complex.exp (z-w)-1) by
      rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one],norm_mul]
    exact (mul_le_mul hw (Complex.norm_exp_sub_one_le h) (norm_nonneg _) hm).trans_eq (by ring)
  refine (norm_sub_le _ _).trans ((add_le_add hz hw).trans ?_)
  rw [← two_mul]
  exact le_mul_of_one_le_right (by positivity) h

end
end
end PolynomialVisits
