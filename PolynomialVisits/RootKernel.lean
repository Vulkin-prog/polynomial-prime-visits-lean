module

public import PolynomialVisits.VisitWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A telescoping bound for both tails of the covariance row -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {d j l n M : ℕ} {S : Finset ℕ} {C K : ℝ}

def rootKernel (j l : ℕ) :=
  if l ≤ j then 1 / √l / √j else √j * (1 / √l / (l:ℝ))

def rootPrimitive (j x : ℕ) := if x ≤ j then 2 * √x / √j else 4 - 2 * √j / √x

theorem root_increment (n : ℕ) :
    1 / √(↑(n+1):ℝ) ≤ 2 * (√(↑(n+1):ℝ) - √(n:ℝ)) := by
  have hp : (0:ℝ) < ↑(n+1) := by positivity
  rw [div_le_iff₀ (sqrt_pos.mpr hp)]
  have he := sq_sqrt hp.le
  push_cast at he ⊢
  nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),sq_nonneg (√((n:ℝ)+1) - √n)]

theorem reciprocal_increment (hn : 0 < n) :
    1 / √(↑(n+1):ℝ) / ↑(n+1) ≤ 2 / √(n:ℝ) - 2 / √(↑(n+1):ℝ) := by
  have hp : (0:ℝ) < ↑(n+1) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hc := sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1))
  have h' := (div_le_iff₀ (sqrt_pos.mpr hp)).mp (root_increment n)
  have hz : √(n:ℝ) ≤ 2 * (√(↑(n+1):ℝ) - √(n:ℝ)) * ↑(n+1) := by
    refine hc.trans ((le_mul_of_one_le_left (sqrt_nonneg _) h').trans_eq ?_)
    rw [mul_assoc,← sq,sq_sqrt hp.le]
  field_simp
  linarith

theorem root_step (hj : 0 < j) (n : ℕ) :
    rootKernel j (n+1) ≤ rootPrimitive j (n+1) - rootPrimitive j n := by
  have hp : 0 < √(j:ℝ) := by positivity
  by_cases hn : n+1 ≤ j
  · rw [rootKernel, ite_eq_left hn,rootPrimitive,ite_eq_left hn,rootPrimitive,ite_eq_left (show n ≤ j by omega)]
    rw [← sub_div,← mul_sub]
    exact div_le_div_of_nonneg_right (root_increment n) hp.le
  · have hh : rootPrimitive j n = 4 - 2 * √j / √n := by
      unfold rootPrimitive
      split
      · have : n = j := by omega
        subst n
        field_simp
        ring
      · rfl
    rw [hh,rootKernel,ite_eq_right hn,rootPrimitive,ite_eq_right hn]
    exact (mul_le_mul_of_nonneg_left (reciprocal_increment (show 0 < n by omega)) hp.le).trans_eq
      (by ring)

theorem rootKernel_nonneg (j l : ℕ) : 0 ≤ rootKernel j l := by
  unfold rootKernel
  split <;> positivity

theorem root_row (hj : 0 < j) (hs : S ⊆ Icc 1 M) (hm : j ≤ M) :
    ∑ l ∈ S, rootKernel j l ≤ 4 := by
  refine (sum_le_sum_of_injOn (g := fun n ↦ rootKernel j (n+1)) (t := range M)
    (fun l ↦ l-1) ?_ ?_ ?_ (fun _ _ _ ↦ rootKernel_nonneg _ _)).trans ?_
  · intro l hl k hk he
    have := mem_Icc.mp (hs hl)
    have := mem_Icc.mp (hs hk)
    dsimp at he
    omega
  · intro n hn
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hn
    have := mem_Icc.mp (hs hl)
    exact mem_range.mpr (by omega)
  · intro l hl
    simp [Nat.sub_add_cancel (mem_Icc.mp (hs hl)).1]
  refine (sum_le_sum (s := range M) fun n _ ↦ root_step hj n).trans ?_
  rw [sum_range_sub,show rootPrimitive j 0 = 0 by simp [rootPrimitive], sub_zero]
  unfold rootPrimitive
  split
  · have : M = j := by omega
    subst M
    have hp : 0 < √(j:ℝ) := by positivity
    rw [mul_div_cancel_right₀ _ hp.ne']
    norm_num
  · exact sub_le_self _ (by positivity)

end
end
end PolynomialVisits
