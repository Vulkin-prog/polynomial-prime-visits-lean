module

public import PolynomialVisits.OverlapForm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The resolvent for nonnegative diagonal weights, including zero weights -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology
variable {ι : Type*} [Fintype ι] {D : ι → ι → ℝ}
    {h : ι → ℝ → ℝ} {H u s t z : ℝ} {c v x : ι → ℝ}

def weighted (D : ι → ι → ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun a b ↦ D a b * v b)

theorem weighted_apply (D : ι → ι → ℝ) (v x : ι → ℝ) (a : ι) :
    (weighted D v).mulVec x a = ∑ b, D a b * (v b * x b) := by
  simp [Matrix.mulVec,dotProduct,weighted,mul_assoc]

theorem weighted_kernel (hd : NonnegForm D) (hv : ∀ a, 0 ≤ v a) (hz : z ≤ 0)
    (hx : x = z • (weighted D v).mulVec x) : x = 0 := by
  have he (a : ι) : x a = z * ∑ b, D a b * (v b * x b) := by
    simpa only [Pi.smul_apply,smul_eq_mul,weighted_apply] using congrFun hx a
  have hh (a : ι) (_ : a ∈ univ) : 0 ≤ v a * x a * x a := by
    rw [mul_assoc,← sq]
    exact mul_nonneg (hv a) (sq_nonneg _)
  have he' : (∑ a, v a * x a * x a) ≤ 0 := by
    refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonpos_of_nonneg hz
      (hd fun a ↦ v a * x a))
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_left_comm z,← he]
  have hw (a : ι) : v a * x a = 0 := by
    rcases mul_eq_zero.mp ((single_le_sum hh (mem_univ a) |>.trans he').antisymm
      (hh a (mem_univ a))) with h|h
    · exact h
    · rw [h,mul_zero]
  ext a
  simpa only [hw,mul_zero,sum_const_zero,Pi.zero_apply] using he a

variable [DecidableEq ι]

theorem weighted_unit (hd : NonnegForm D) (hv : ∀ a, 0 ≤ v a) (hz : z ≤ 0) :
    IsUnit (1 - z • weighted D v) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun y w he ↦ sub_eq_zero.mp ?_
  have he' : (1 - z • weighted D v).mulVec (y-w) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec] at he'
  exact weighted_kernel hd hv hz (sub_eq_zero.mp he')

end Occupation

end
end
end PolynomialVisits
