module

public import PolynomialVisits.DivisorCoefficients
public import PolynomialVisits.SquareTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed level as an initial sum and its complementary remainder -/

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

variable {η : ℝ} {d : ℕ}

def remainderSum (x η : ℝ) (j k m : ℕ) :=
  ∑ d ∈ (parts x j m).filter (fun d : ℕ ↦ x^(1-η) < d), divisorCoeff k d

def remainderMean (P : ℤ[X]) (x η : ℝ) (j k : ℕ) (W : ℕ → ℂ) :=
  complexMean (dyad x) (fun n ↦ W n * sign (smallSign P x j n) *
    remainderSum x η j k (sizeValue P n))

theorem split_level (hx : 0 < x) (hn : n ≠ 0) (j k : ℕ) (η : ℝ) :
    initialSum x η j (divisorCoeff k) n + remainderSum x η j k n =
      if above x j n = k then 1 else 0 := by
  rw [initialSum,←sum_filter,remainderSum,←level_sum hn]
  have he : (initial x η j).filter (fun d ↦ d ∣ n) =
      (parts x j n).filter (fun d : ℕ ↦ ¬x^(1-η) < d) := by
    ext d
    rw [mem_filter,mem_filter,mem_initial hx,mem_parts,not_lt]
    exact ⟨fun h ↦ ⟨⟨h.2,hn,h.1.2.2⟩,h.1.2.1⟩,
      fun h ↦ ⟨⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn h.1.1),h.2,h.1.2.2⟩,h.1.1⟩⟩
  rw [he,add_comm,sum_filter_add_sum_filter_not]

theorem split_mean (hx : 0 < x) (hn : ∀ n ∈ dyad x, P.eval (n:ℤ) ≠ 0)
    (j k : ℕ) (η : ℝ) (W : ℕ → ℂ) :
    initialMean P x η j W (divisorCoeff k) + remainderMean P x η j k W =
      parity k * density (dyad x) (largeCount P x) (full P W) j k := by
  rw [initialMean,remainderMean,density,complexMean,complexMean,complexMean,
    ←add_div,←mul_div_assoc,mul_sum,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n h ↦ ?_
  have hd : sizeValue P n ≠ 0 := Int.natAbs_ne_zero.mpr (hn n h)
  simp only [←mul_add,split_level hx hd,largeCount,full,ArithmeticFunction.liouville_apply hd,
    ←low_add x j,low_eq,parity]
  by_cases hh : above x j (sizeValue P n) = k
  · rw [hh]
    simp only [ite_true,mul_one,pow_add]
    push_cast
    have hu := parity_sq k
    unfold parity at hu
    linear_combination -W n * (-1:ℂ)^low x j (sizeValue P n) * hu
  simp [hh]

theorem complement (hx : 1 ≤ x) (hn : n ∈ dyad x)
    (hd : d ∣ n^2+1) (hh : x^(1-η) < (d:ℝ)) :
    (((n^2+1)/d:ℕ):ℝ) ≤ 5*x^(1+η) := by
  have hx' := zero_lt_one.trans_le hx
  have ht := (mem_dyad hx'.le).mp hn
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d from (by positivity : 0 < x^(1-η)).trans hh)
  rw [←Nat.cast_mul,Nat.div_mul_cancel hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh.le (by positivity))
  rw [mul_assoc,←Real.rpow_add hx',show 1+η+(1-η)=2 by ring,Real.rpow_two]
  push_cast
  nlinarith [sq_nonneg ((n:ℝ)-x)]

end Signs

end
end
end PolynomialVisits
