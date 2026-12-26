module

public import PolynomialVisits.NormBalls
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two elementary uniform estimates for rational primes -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {p n : ℕ}

theorem floor_factorial (hp : p.Prime) (hn : p ≤ n) :
    n ≤ 2 * p * n.factorial.factorization p := by
  have hb : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hi : 1 ∈ Ico 1 (Nat.log p n + 2) := mem_Ico.mpr ⟨le_rfl,by omega⟩
    simpa using single_le_sum (f := fun i ↦ n / p^i) (fun _ _ ↦ Nat.zero_le _) hi
  refine le_trans ?_ (Nat.mul_le_mul_left (2*p) hb)
  have he := Nat.div_add_mod n p
  have hl := Nat.mod_lt n hp.pos
  have hm : p ≤ p*(n/p) := Nat.le_mul_of_pos_right _ (Nat.div_pos hn hp.pos)
  rw [mul_assoc]
  omega

theorem log_primes_le (hn : 0 < n) :
    (∑ p ∈ n.primesLE, log p * (p:ℝ)⁻¹) ≤ 2 * log n := by
  have hs : n.primesLE ⊆ n.factorial.factorization.support := by
    rw [Nat.support_factorization]
    intro p hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp',Nat.dvd_factorial hp'.pos hle,n.factorial_ne_zero⟩
  have hf : log n.factorial ≤ (n:ℝ) * log n := by
    have hu := log_le_log (show (0:ℝ) < n.factorial by positivity)
      (Nat.cast_le.mpr n.factorial_le_pow)
    simpa [log_pow] using hu
  rw [log_nat_eq_sum_factorization,Finsupp.sum] at hf
  have he := (sum_le_sum_of_subset_of_nonneg hs (f := fun p ↦
    (n.factorial.factorization p:ℝ) * log p)
      (fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))).trans hf
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  rw [mul_sum,mul_left_comm (n:ℝ) 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he zero_le_two)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := Nat.mem_primesLE.mp hp
  have hb : (n:ℝ) ≤ 2 * p * (n.factorial.factorization p:ℝ) := by
    exact_mod_cast floor_factorial hp₂ hp₁
  have hx : (0:ℝ) < p := Nat.cast_pos.mpr hp₂.pos
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hb (log_natCast_nonneg p)]

theorem square_primes_le (n : ℕ) :
    (∑ p ∈ n.primesLE, ((p:ℝ)⁻¹)^2) ≤ 1 := by
  have hs : n.primesLE ⊆ Ico 2 (n+2) := by
    intro p hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
    exact mem_Ico.mpr ⟨hp'.two_le,by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sq_nonneg _)).trans ?_
  have he := sum_Ico_add (fun p : ℕ ↦ ((p:ℝ)⁻¹)^2) 0 n 2
  rw [zero_add,←range_eq_Ico] at he
  rw [← he]
  refine le_trans (sum_le_sum (g := fun i : ℕ ↦ ((i:ℝ)+1)⁻¹ - ((i:ℝ)+2)⁻¹) ?_) ?_
  · intro i _
    rw [add_comm 2 i]
    push_cast
    field_simp
    linarith
  · have hh := sum_range_sub' (fun i : ℕ ↦ ((i:ℝ)+1)⁻¹) n
    simp only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,Nat.cast_zero,
      zero_add,inv_one] at hh
    rw [hh]
    exact sub_le_self _ (by positivity)

end
end
end PolynomialVisits.IdealSums
