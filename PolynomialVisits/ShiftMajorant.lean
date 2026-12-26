module

public import PolynomialVisits.ScalarMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A simultaneous majorant for all integer shifts in a box -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {s : ℝ≥0} {z : ℤ} {h : ℕ}

def totalShift (p : ℤ → ℝ) (h : ℕ) (z : ℤ) :=
  ∑ r ∈ Icc (-(h:ℤ)) (h:ℤ), |p (z+r) - p (z+r-1)|

theorem shift_telescope (p : ℤ → ℝ) {a b : ℤ} (ha : z-h ≤ a) (hb : b ≤ z+h)
    (hab : a ≤ b) : |p b - p a| ≤ totalShift p h z := by
  let v (k : ℕ) := a + (k:ℤ) + 1 - z
  let T := range (b-a).toNat
  have hv : Function.Injective v := by
    intro k l he
    unfold v at he
    omega
  have ht : T.image v ⊆ Icc (-(h:ℤ)) (h:ℤ) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hk
    rw [mem_Icc]
    unfold v
    omega
  have he : p b - p a = ∑ r ∈ T.image v, (p (z+r) - p (z+r-1)) := by
    rw [sum_image hv.injOn]
    have he := sum_range_sub (fun n : ℕ ↦ p (a+n)) (b-a).toNat
    rw [show a + ((b-a).toNat:ℤ) = b by omega, Nat.cast_zero, add_zero] at he
    rw [← he]
    exact sum_congr rfl fun k _ ↦ by
      rw [show z + v k = a + ((k+1:ℕ):ℤ) by unfold v; omega,
        show a + ((k+1:ℕ):ℤ) - 1 = a+k by omega]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ abs_nonneg _)

def shiftMajorant (s : ℝ≥0) (h : ℕ) (z : ℤ) := atom s z + totalShift (atom s) h z

theorem shiftMajorant_nonneg (s : ℝ≥0) (h : ℕ) (z : ℤ) :
    0 ≤ shiftMajorant s h z :=
  add_nonneg (atom_nonneg _ _) (sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem shiftMajorant_le (s : ℝ≥0) {x z : ℤ} (hx : |x-z| ≤ (h:ℤ)) :
    atom s x ≤ shiftMajorant s h z := by
  have hh : |atom s x - atom s z| ≤ totalShift (atom s) h z := by
    have := abs_le.mp hx
    rcases le_total z x with h'|h'
    · exact shift_telescope _ (by omega) (by omega) h'
    · rw [abs_sub_comm]
      exact shift_telescope _ (by omega) (by omega) h'
  unfold shiftMajorant
  linarith [(abs_le.mp hh).2]

theorem shiftMajorant_sum (hs : 0 < (s:ℝ)) (T : Finset ℤ) (h : ℕ) :
    ∑ z ∈ T, shiftMajorant s h z ≤ 1 + (2*(h:ℝ)+1) * (1 / √(s:ℝ)) := by
  have he (r : ℤ) (_ : r ∈ Icc (-(h:ℤ)) (h:ℤ)) :
      ∑ z ∈ T, |atom s (z+r) - atom s (z+r-1)| ≤ 1 / √(s:ℝ) := by
    have hv : Function.Injective (fun z : ℤ ↦ z+r) := fun _ _ h ↦ add_right_cancel h
    simpa only [sum_image hv.injOn] using atom_variation hs (T.image (fun z ↦ z+r))
  simp only [shiftMajorant,totalShift,sum_add_distrib]
  rw [sum_comm (t := Icc (-(h:ℤ)) h)]
  refine add_le_add (((atom_sum s).summable.sum_le_tsum T (fun _ _ ↦ atom_nonneg _ _)).trans_eq
    (atom_sum s).tsum_eq) ((sum_le_sum he).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Int.card_Icc,show ((h:ℤ)+1 - -h).toNat = 2*h+1 by omega]
  push_cast
  rfl

end
end
end PolynomialVisits
