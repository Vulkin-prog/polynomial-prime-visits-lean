module

public import PolynomialVisits.LocalError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalizing sums and the weights for the visit estimate -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {d j l n M : ℕ} {S : Finset ℕ} {C K : ℝ}

def visitMass (d j : ℕ) := ∑ x ∈ range j, 1 / atomScale d (x+1)

def visitWeight (d j : ℕ) := 1 / (atomScale d j * visitMass d j)

theorem visitMass_eq (d j : ℕ) :
    visitMass d j = ∑ x ∈ Icc 1 j, 1 / atomScale d x := by
  refine sum_bij' (fun x _ ↦ x+1) (fun y _ ↦ y-1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hx⟩
  · intro y hy
    have := mem_Icc.mp hy
    exact mem_range.mpr (by omega)
  · intro x _
    exact Nat.add_sub_cancel _ _
  · intro y hy
    exact Nat.sub_add_cancel (mem_Icc.mp hy).1
  · intro x _
    rfl

theorem visitMass_nonneg (d j : ℕ) : 0 ≤ visitMass d j :=
  sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (atomScale_nonneg _ _)

theorem visitMass_mono (d : ℕ) (h : j ≤ l) : visitMass d j ≤ visitMass d l :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ ↦
    div_nonneg zero_le_one (atomScale_nonneg _ _)

theorem visitMass_one (d : ℕ) (h : 0 < j) : 1 ≤ visitMass d j := by
  simpa [visitMass,atomScale] using visitMass_mono d (j := 1) h

theorem visitMass_pos (d : ℕ) (h : 0 < j) : 0 < visitMass d j :=
  zero_lt_one.trans_le (visitMass_one d h)

theorem visitMass_double (d : ℕ) (j : ℕ) : visitMass d (2*j) ≤ 2 * visitMass d j := by
  rw [two_mul,two_mul,visitMass,sum_range_add]
  exact add_le_add le_rfl (sum_le_sum fun i _ ↦
    one_div_le_one_div_of_le (scale_pos_time (Nat.succ_pos _)) (atomScale_mono d (by omega)))

theorem visitMass_lower (d j : ℕ) : (j:ℝ) ≤ atomScale d j * visitMass d j := by
  rw [visitMass,mul_sum]
  conv_lhs => rw [show (j:ℝ) = ∑ _x ∈ range j, (1:ℝ) by simp]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  rw [mul_one_div]
  exact (one_le_div (scale_pos_time (Nat.succ_pos _))).mpr (atomScale_mono d hi')

theorem visitWeight_nonneg (d j : ℕ) : 0 ≤ visitWeight d j :=
  div_nonneg zero_le_one (mul_nonneg (atomScale_nonneg _ _) (visitMass_nonneg _ _))

theorem visitWeight_bound (d : ℕ) (hj : 0 < j) : visitWeight d j ≤ 1 / (j:ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast hj) (visitMass_lower d j)

theorem atomScale_double (d : ℕ) (h : j ≤ 2*l) : atomScale d j ≤ 2^d * atomScale d l := by
  rw [atomScale,atomScale,← mul_pow]
  apply pow_le_pow_left₀ (sqrt_nonneg _)
  rw [sqrt_le_iff]
  have h' : (j:ℝ) ≤ 2*l := by exact_mod_cast h
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  exact ⟨by positivity,by linarith⟩

end
end
end PolynomialVisits
