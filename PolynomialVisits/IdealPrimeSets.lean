module

public import PolynomialVisits.RationalFibers
public import PolynomialVisits.EulerControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime ideals above a finite list of rational primes -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
  {p q n : ℕ} {I J : Ideal (𝓞 K)}

def through (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  n.primesLE.biUnion (overPrime K)

theorem through_sum (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (f : Ideal (𝓞 K) → ℝ) :
    ∑ I ∈ through K n, f I = ∑ p ∈ n.primesLE, ∑ I ∈ overPrime K p, f I :=
  sum_biUnion (fun _ _ _ _ h ↦ overPrime_disjoint h)

theorem prime_through (hi : I ∈ through K n) : Prime I ∧ 1 < absNorm I := by
  obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
  have ht := (Nat.mem_primesLE.mp hp).2
  exact ⟨overPrime_prime ht hi,ht.one_lt.trans_le (prime_le_norm ht hi)⟩

theorem distinct_through (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    DistinctPrimes absNorm (through K n) := by
  refine ⟨fun _ hi ↦ (prime_through hi).1,fun _ hi ↦ (prime_through hi).2,?_⟩
  intro I hi J hj h
  have he := ((prime_through hi).1.dvd_prime_iff_associated (prime_through hj).1).mp h
  exact le_antisymm (dvd_iff_le.mp he.symm.dvd) (dvd_iff_le.mp h)

theorem through_covers (hi : I ∈ idealBall K n) (hu : I ≠ 1) :
    ∃ P ∈ through K n, P ∣ I := by
  obtain ⟨hpos,hle⟩ := ((idealBall_ball K n).mem I).mp hi
  have hn : I ≠ 0 := by intro e; simp [e] at hpos
  have hh : ¬IsUnit I := fun h ↦ hu ((Ideal.isUnit_iff.mp h).trans one_eq_top.symm)
  obtain ⟨P,hP,hPI⟩ := WfDvdMonoid.exists_irreducible_factor hh hn
  have : P.IsPrime := isPrime_of_prime hP.prime
  let : NeZero P := ⟨hP.ne_zero⟩
  let p := absNorm (under ℤ P)
  have hp : p.Prime := Nat.absNorm_under_prime P
  have hmem : P ∈ overPrime K p := mem_overPrime.mpr
    ⟨by assumption,(liesOver_iff _ _).mpr (Int.ideal_span_absNorm_eq_self _)⟩
  have hpn := (prime_le_norm hp hmem).trans
    ((Nat.le_of_dvd hpos (map_dvd absNorm hPI)).trans hle)
  exact ⟨P,mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨hpn,hp⟩,hmem⟩,hPI⟩

theorem fiber_log (K : Type*) [Field K] [NumberField K] (hp : p.Prime) :
    L absNorm (overPrime K p) ≤ Module.finrank ℤ (𝓞 K) * (log p * (p:ℝ)⁻¹) := by
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h₁ := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (inertia_sum K hp))
    (mul_nonneg (log_natCast_nonneg p) (inv_nonneg.mpr h₀.le))
  refine le_trans ?_ h₁
  rw [Nat.cast_sum,sum_mul]
  refine sum_le_sum ?_
  intro I hi
  have hle : (p:ℝ) ≤ absNorm I := Nat.cast_le.mpr (prime_le_norm hp hi)
  have he : log (absNorm I) = I.inertiaDeg ℤ * log p := by
    rw [overPrime_norm hi,Nat.cast_pow,log_pow]
  rw [he,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h₀ hle)
    (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))

theorem through_log (K : Type*) [Field K] [NumberField K] (hn : 0 < n) :
    L absNorm (through K n) ≤ Module.finrank ℤ (𝓞 K) * (2 * log n) := by
  rw [L,through_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_primes_le hn) (Nat.cast_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun p hp ↦ fiber_log K (Nat.mem_primesLE.mp hp).2

theorem through_square (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Q absNorm (through K n) ≤ Module.finrank ℤ (𝓞 K) := by
  have ht := mul_le_mul_of_nonneg_left (square_primes_le n)
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℤ (𝓞 K)))
  rw [mul_one,mul_sum] at ht
  rw [Q,through_sum]
  refine le_trans (sum_le_sum ?_) ht
  intro p h
  have hp := (Nat.mem_primesLE.mp h).2
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  refine le_trans (b := ∑ _ ∈ overPrime K p, ((p:ℝ)⁻¹)^2) (sum_le_sum fun I hi ↦ ?_) ?_
  · exact pow_le_pow_left₀ (w_nonneg absNorm I)
      (inv_anti₀ h₀ (Nat.cast_le.mpr (prime_le_norm hp hi))) _
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_overPrime K hp)) (sq_nonneg _)

end
end
end PolynomialVisits.IdealSums
