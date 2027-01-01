module

public import PolynomialVisits.ShiftResultant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling all primes with a common root by one integer -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}

/-- A nonzero multiple of every prime at which two distinct coordinates share a root. -/
def Carrier (P : ι → ℤ[X]) (s : ι → ℤ) (d : ℕ) :=
  d ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬p ∣ d → separated P s p

section
variable [o : LinearOrder ι]
theorem RelativelyPrime.carrier (h : RelativelyPrime P s) (hP : Family P) :
    Carrier P s (resultProduct P s).natAbs :=
  ⟨Int.natAbs_ne_zero.mpr h.nonzero,fun _ _ hp ↦ separated_of_not_dvd hP hp⟩

include o in
theorem polynomial_carrier (hP : Family P) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {s}, ShiftBound s C L → RelativelyPrime P s →
      ∃ d : ℕ, Carrier P s d ∧ log d ≤ B*L := by
  obtain ⟨B,hB,h⟩ := product_size hC P
  refine ⟨B,hB,?_⟩
  intro L hL s hs hp
  refine ⟨_,hp.carrier hP,(log_le_iff_le_exp
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hp.carrier hP).1))).mpr ?_⟩
  have he (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [he]
  exact h hL hs
end

theorem number_bad {d : ℕ} (h : d ≠ 0) : (d.primeFactors.card:ℝ) ≤ 2*log d := by
  have hp (p) (hh : p ∈ d.primeFactors) : (2:ℝ) ≤ p := by
    exact_mod_cast (Nat.mem_primeFactors.mp hh).1.two_le
  have ha (p) (hh : p ∈ d.primeFactors) : (1:ℝ)/2 ≤ log p := by
    have he := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at he
    exact he.trans (log_le_log (by norm_num) (hp p hh))
  have he : (∏ p ∈ d.primeFactors, (p:ℝ)) ≤ d := by
    rw [←Nat.cast_prod]
    exact Nat.cast_le.mpr <| Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd d)
  have hc : ∀ p ∈ d.primeFactors, (0:ℝ) < p := fun p h ↦ lt_of_lt_of_le (by norm_num) (hp p h)
  have hh := log_le_log (prod_pos hc) he
  rw [log_prod (fun p h ↦ (hc p h).ne')] at hh
  have hs := sum_le_sum ha
  rw [sum_const,nsmul_eq_mul] at hs
  linarith

theorem bad_primes {d : ℕ} (h : d ≠ 0) (hp : ∀ p ∈ T, p.Prime)
    (hy : 0 < y) (hb : ∀ p ∈ T, y ≤ p) :
    ∑ p ∈ T with p ∣ d, (p:ℝ)⁻¹ ≤ 2 * log d / y := by
  have he : T.filter (· ∣ d) ⊆ d.primeFactors := by
    intro p hh
    obtain ⟨ha,hb⟩ := mem_filter.mp hh
    exact Nat.mem_primeFactors.mpr ⟨hp p ha,hb,h⟩
  have hg (p) (hh : p ∈ T.filter (· ∣ d)) : (p:ℝ)⁻¹ ≤ y⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le hy (hb p (mem_filter.mp hh).1)
  refine (sum_le_sum hg).trans ?_
  rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card he)).trans
    (number_bad h)) (inv_nonneg.mpr hy.le)

end
end
end PolynomialVisits.Valuations
