module

public import PolynomialVisits.RootKernel
public import PolynomialVisits.LagKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Schur summation for the visit indicators, including both endpoints -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {d j l n M : ℕ} {S : Finset ℕ} {C K : ℝ}

def visitFactor (d : ℕ) (C : ℝ) := C * 2^d * 2

def rowPrice (d : ℕ) (C K : ℝ) := visitFactor d C * 4 + K * 4

theorem near_weight (d : ℕ) (hj : 0 < j) (hl : 0 < l)
    (hlj : l ≤ 2*j) (hjl : j ≤ 2*l) (hc : 0 ≤ C) :
    visitWeight d l * (C * atomScale d (max j l) / atomScale d (lag j l + 1)) ≤
      visitFactor d C * lagKernel d j l := by
  have ht := atomScale_double d (max_le hjl (by omega : l ≤ 2*l))
  have hs := (visitMass_mono d hjl).trans (visitMass_double d l)
  have hp := scale_pos_time (d := d) hl
  have hq := visitMass_pos d hl
  have hr := visitMass_pos d hj
  have h₀ := scale_pos_time (d := d) (Nat.succ_pos (lag j l))
  rw [lagKernel,ite_eq_left hlj,visitFactor,visitWeight]
  field_simp
  have he := mul_le_mul_of_nonneg_left (mul_le_mul ht hs hr.le (by positivity)) hc
  linarith only [he]

theorem far_weight (d : ℕ) (hj : 0 < j) (hl : 0 < l) (hk : 0 ≤ K) :
    visitWeight d l * (K * √(min j l : ℕ) / √(max j l : ℕ)) ≤
      K * rootKernel j l := by
  have hl' : 0 < (l:ℝ) := by positivity
  have hj' : 0 < (j:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_right (visitWeight_bound d hl) (by positivity)).trans_eq ?_
  rcases le_or_gt l j with h|h
  · rw [min_eq_right h,max_eq_left h,rootKernel,ite_eq_left h]
    field_simp
    rw [sq_sqrt hl'.le,mul_comm K]
  · have hh : ¬ l ≤ j := by omega
    rw [min_eq_left h.le,max_eq_right h.le,rootKernel,ite_eq_right hh]
    ring

variable {f : ℕ → ℕ → ℝ}

/-- The two off-diagonal estimates suffice on any subset of observation times. -/
structure RowBounds (d : ℕ) (S : Finset ℕ) (C K : ℝ) (f : ℕ → ℕ → ℝ) : Prop where
  left : 0 ≤ C
  right : 0 ≤ K
  symm : ∀ j ∈ S, ∀ l ∈ S, f j l = f l j
  near : ∀ j ∈ S, ∀ l ∈ S, j ≤ l → l ≤ 2*j →
    f j l ≤ C * atomScale d l / atomScale d (l-j+1)
  far : ∀ j ∈ S, ∀ l ∈ S, 2*j < l → f j l ≤ K * √j / √l

variable (H : RowBounds d S C K f) (hs : S ⊆ Icc 1 M)
include H hs

theorem RowBounds.majorant (hj : j ∈ S) (hl : l ∈ S) :
    visitWeight d l * f j l ≤ visitFactor d C * lagKernel d j l + K*rootKernel j l := by
  have hp := (mem_Icc.mp (hs hj)).1
  have hq := (mem_Icc.mp (hs hl)).1
  have hc := H.left
  have hw := visitWeight_nonneg d l
  by_cases h : l ≤ 2*j ∧ j ≤ 2*l
  · have hh : f j l ≤ C * atomScale d (max j l) / atomScale d (lag j l + 1) := by
      rcases le_total j l with he|he
      · simpa only [max_eq_right he,lag,Nat.sub_eq_zero_of_le he,zero_add]
          using H.near j hj l hl he h.1
      · rw [H.symm j hj l hl]
        simpa only [max_eq_left he,lag,Nat.sub_eq_zero_of_le he,add_zero]
          using H.near l hl j hj he h.2
    exact (mul_le_mul_of_nonneg_left hh hw).trans ((near_weight d hp hq h.1 h.2 hc).trans
      (le_add_of_nonneg_right (mul_nonneg H.right (rootKernel_nonneg _ _))))
  have hh : f j l ≤ K * √(min j l : ℕ) / √(max j l : ℕ) := by
    rcases le_total j l with he|he
    · rw [min_eq_left he,max_eq_right he]
      exact H.far j hj l hl (by omega)
    rw [H.symm j hj l hl,min_eq_right he,max_eq_left he]
    exact H.far l hl j hj (by omega)
  exact (mul_le_mul_of_nonneg_left hh hw).trans ((far_weight d hp hq H.right).trans
    (le_add_of_nonneg_left (mul_nonneg (by unfold visitFactor; positivity)
      (lagKernel_nonneg _ _ _))))

theorem RowBounds.row (hj : j ∈ S) :
    ∑ l ∈ S, visitWeight d l * f j l ≤ rowPrice d C K := by
  have hc := H.left
  obtain ⟨hp,hm⟩ := mem_Icc.mp (hs hj)
  refine (sum_le_sum (s := S) fun _ hl ↦ H.majorant hs hj hl).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,rowPrice]
  exact add_le_add (mul_le_mul_of_nonneg_left (lag_row d hp S) (by unfold visitFactor; positivity))
    (mul_le_mul_of_nonneg_left (root_row hp hs hm) H.right)

end
end
end PolynomialVisits
