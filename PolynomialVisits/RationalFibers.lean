module

public import PolynomialVisits.IdealBalls
public import PolynomialVisits.PrimeWeights
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Ideal.Int

/-! # Prime ideals grouped by the rational prime below -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
  {p q n : ℕ} {I J : Ideal (𝓞 K)}

def overPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (span {(p : ℤ)})).toFinset

theorem mem_overPrime :
    I ∈ overPrime K p ↔ I ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := by
  simp [overPrime]

theorem under_overPrime (hi : I ∈ overPrime K p) : absNorm (under ℤ I) = p := by
  have he := (liesOver_iff _ _).mp (mem_overPrime.mp hi).2
  rw [← he]
  simp

theorem overPrime_disjoint (h : p ≠ q) :
    Disjoint (overPrime K p) (overPrime K q) := by
  rw [disjoint_left]
  exact fun _ hp hq ↦ h ((under_overPrime hp).symm.trans (under_overPrime hq))

theorem overPrime_norm (hi : I ∈ overPrime K p) : absNorm I = p^(I.inertiaDeg ℤ) := by
  have : I.IsPrime := (mem_overPrime.mp hi).1
  have : I.LiesOver (span {(p:ℤ)}) := (mem_overPrime.mp hi).2
  exact (pow_inertiaDeg p I).symm

theorem inertia_pos (hi : I ∈ overPrime K p) : 0 < I.inertiaDeg ℤ := by
  have : I.IsPrime := (mem_overPrime.mp hi).1
  exact inertiaDeg_pos _ _

theorem prime_le_norm (_hp : p.Prime) (hi : I ∈ overPrime K p) : p ≤ absNorm I := by
  rw [overPrime_norm hi]
  exact Nat.le_self_pow (inertia_pos hi).ne' p

theorem overPrime_prime (hp : p.Prime) (hi : I ∈ overPrime K p) : Prime I := by
  refine prime_of_isPrime ?_ (mem_overPrime.mp hi).1
  exact absNorm_eq_zero_iff.not.mp (hp.pos.trans_le (prime_le_norm hp hi)).ne'

theorem inertia_sum (K : Type*) [Field K] [NumberField K] (hp : p.Prime) :
    ∑ I ∈ overPrime K p, I.inertiaDeg ℤ ≤ Module.finrank ℤ (𝓞 K) := by
  let : Fact p.Prime := ⟨hp⟩
  let P := span {(p:ℤ)}
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime _
  let := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) P).fintype
  rw [← sum_ramification_inertia_eq_finrank P (𝓞 K)]
  let f (I : Ideal (𝓞 K)) := I.ramificationIdx ℤ * I.inertiaDeg ℤ
  refine le_trans (b := ∑ I ∈ overPrime K p, f I) (sum_le_sum fun I hi ↦ ?_) ?_
  · have : I.IsPrime := (mem_overPrime.mp hi).1
    exact Nat.le_mul_of_pos_left _ (ramificationIdx_pos ℤ I)
  · refine le_of_eq (sum_bij (fun I hi ↦ ⟨I,mem_overPrime.mp hi⟩)
      (fun _ _ ↦ mem_univ _) (fun _ _ _ _ he ↦ congrArg Subtype.val he) ?_
      (fun _ _ ↦ rfl))
    exact fun I _ ↦ ⟨I.1,mem_overPrime.mpr I.2,Subtype.ext rfl⟩

theorem card_overPrime (K : Type*) [Field K] [NumberField K] (hp : p.Prime) :
    (overPrime K p).card ≤ Module.finrank ℤ (𝓞 K) := by
  refine le_trans ?_ (inertia_sum K hp)
  simpa using (sum_le_sum (s := overPrime K p) (f := fun _ ↦ 1)
    (g := fun I ↦ I.inertiaDeg ℤ) fun _ hi ↦ inertia_pos hi)

end
end
end PolynomialVisits.IdealSums
