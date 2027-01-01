module

import VisitsSolution

/-! # Regression checks for common roots of two translates

For X and X + h the common-root primes divide h. A prime power shift
therefore tests whether eligibility incorrectly charges multiplicity.
These checks use the definitions exported by the solution.
-/

open Polynomial Real Visits Visits.Valuations

namespace PrimeCarrierTest

private noncomputable def pair (_ : Bool) : ℤ[X] := X
private def shift (h : ℕ) (i : Bool) : ℤ := if i then h else 0

private theorem separation (h m : ℕ) : separated pair (shift h) m ↔ ¬m ∣ h := by
  constructor
  · intro hs hd
    have he := hs 0 false true (by simp [value, pair, shift])
      (by simpa [value, pair, shift] using Int.natCast_dvd_natCast.mpr hd)
    exact Bool.false_ne_true he
  · intro hn z i j hi hj
    have step (hx : (m : ℤ) ∣ z) (hy : (m : ℤ) ∣ (z : ℤ) + h) : False := by
      have hh : (m : ℤ) ∣ (h : ℤ) := by simpa using dvd_sub hy hx
      exact hn (Int.natCast_dvd_natCast.mp hh)
    cases i <;> cases j <;> try rfl
    · exact (step (by simpa [value, pair, shift] using hi)
        (by simpa [value, pair, shift] using hj)).elim
    · exact (step (by simpa [value, pair, shift] using hj)
        (by simpa [value, pair, shift] using hi)).elim

private theorem primePower {p k d : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Carrier pair (shift (p^k)) d ↔ d ≠ 0 ∧ p ∣ d := by
  constructor
  · intro hd
    refine ⟨hd.1, ?_⟩
    by_contra hn
    exact (separation _ _).mp (hd.2 p hp hn) (dvd_pow_self p hk)
  · rintro ⟨hd, hd'⟩
    refine ⟨hd, fun q hq hn ↦ (separation _ _).mpr ?_⟩
    exact fun h ↦ hn (dvd_trans (hq.dvd_of_dvd_pow h) hd')

example : RelativelyPrime pair (shift 4) := by
  have hc : IsCoprime (X : ℚ[X]) (X + 4) := by
    refine ⟨-C (1/4 : ℚ), C (1/4 : ℚ), ?_⟩
    rw [mul_add, neg_mul, ← add_assoc, neg_add_cancel, zero_add]
    simpa only [map_mul, map_ofNat, map_one] using congrArg (C : ℚ →+* ℚ[X]) (show (1/4 : ℚ) * 4 = 1 by norm_num)
  intro i j h
  cases i <;> cases j
  · exact (h rfl).elim
  · simpa [translated, pair, shift] using hc
  · simpa [translated, pair, shift] using hc.symm
  · exact (h rfl).elim

example : Carrier pair (shift 4) 2 ∧ ¬separated pair (shift 4) 4 := by
  constructor
  · exact (primePower (k := 2) Nat.prime_two (by decide)).mpr ⟨by decide, dvd_refl _⟩
  · exact fun hs ↦ (separation _ _).mp hs (dvd_refl _)

example (A L t : ℝ) :
    goodTime pair (shift 4) A L t ↔ L^2 ≤ cutAt (exp L) t ∨ log 2 ≤ A := by
  unfold goodTime
  refine or_congr Iff.rfl ?_
  have h (d : ℕ) : Carrier pair (shift 4) d ↔ d ≠ 0 ∧ 2 ∣ d :=
    primePower (k := 2) Nat.prime_two (by decide)
  constructor
  · rintro ⟨d, hd, he⟩
    obtain ⟨hn, hm⟩ := (h d).mp hd
    exact (log_le_log (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm)).trans he
  · exact fun ha ↦ ⟨2, (h 2).mpr ⟨by decide, dvd_refl _⟩, by simpa using ha⟩

end PrimeCarrierTest
