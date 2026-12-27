module

public import PolynomialVisits.ShortSum
public import PolynomialVisits.HitProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second moments of a signed sum of displaced indicators -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

def response (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (w : ℤ) (d : ℕ → ℝ) (n : ℕ) (z : Ω) :=
  ∑ i ∈ range n, d i * diff X k w i z

variable {d : ℕ → ℝ}

theorem integrable_response (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (w : ℤ) (d : ℕ → ℝ) (n : ℕ) :
    Integrable (fun z ↦ response X k w d n z ^ 2) μ := by
  refine bounded (a := (∑ i ∈ range n, |d i|)^2) fun z ↦ ?_
  rw [abs_pow]
  unfold response
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs ..).trans ?_) _
  refine sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (diff_bound ..)

def entry (μ : Measure Ω) (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (w : ℤ)
    (d : ℕ → ℝ) (T : ℝ) (i j : ℕ) :=
  d i * d j * (√T * ∫ z, diff X k w i z * diff X k w j z ∂μ)

theorem response_square (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (w : ℤ) (d : ℕ → ℝ) (n : ℕ) :
    √T * (∫ z, response X k w d n z ^ 2 ∂μ) =
      ∑ i ∈ range n, ∑ j ∈ range n, entry μ X k w d T i j := by
  let f (i j : ℕ) (z : Ω) := d i * d j * (diff X k w i z * diff X k w j z)
  have he (z) : response X k w d n z ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, f i j z := by
    rw [sq,response,sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by unfold f;ring
  have hf i j : Integrable (f i j) μ := (diff_diff ..).const_mul _
  simp only [he]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hf i j)),mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hf i j),mul_sum]
  exact sum_congr rfl fun j _ ↦ by unfold entry f;rw [integral_const_mul,mul_left_comm]

variable (D : Model μ X T m C n) (hd : ∀ i, i < n → |d i| ≤ 2)
include D hd

theorem Model.energy (k : ℕ → ℤ) (w : ℤ) :
    √T * (∫ z, response X k w d n z ^ 2 ∂μ) ≤
      n * (8*C + 16*C^2*|(w:ℝ)| * ell n) := by
  rw [response_square,show 16*C^2*|(w:ℝ)| = 2*(8*C^2*|(w:ℝ)|) by ring]
  refine triangle _ D.length (by positivity) ?_ ?_ ?_
  · intro i j
    rw [entry,entry,mul_comm (d i)]
    simp_rw [mul_comm (diff X k w i _)]
  · intro i hi
    have hc := D.nonneg
    rw [entry]
    refine (mul_le_mul_of_nonneg_left (D.diag hi k w) (mul_self_nonneg _)).trans ?_
    rw [←sq,←sq_abs (d i)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i hi) 2)
      (by positivity)).trans_eq (by ring)
  intro i j hij hj
  rw [entry]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg T)]
  refine (mul_le_mul (mul_le_mul (hd i (hij.trans hj)) (hd j hj) (abs_nonneg _) (by norm_num))
    (D.off_diag hij hj k w) (by positivity) (by norm_num)).trans_eq ?_
  ring

end Short

end
end
end PolynomialVisits
