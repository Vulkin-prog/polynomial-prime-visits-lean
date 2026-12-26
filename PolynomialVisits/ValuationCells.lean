module

public import PolynomialVisits.LocalValuations
public import PolynomialVisits.ArithmeticRates
public import PolynomialVisits.PeriodAverages
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local cells with zero valuations included -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}

def value {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ) (i : ι) :=
  (P i).eval ((z:ℤ)+s i)

def order {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (z p : ℕ) (i : ι) :=
  (value P s z i).natAbs.factorization p

def Good {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ) := ∀ i, value P s z i ≠ 0

def high (u : ι → ℕ) := univ.sup u

theorem le_high (u : ι → ℕ) (i : ι) : u i ≤ high u := le_sup (mem_univ i)

theorem high_zero : high u = 0 ↔ u = 0 := by
  constructor
  · intro h
    exact funext fun i ↦ Nat.eq_zero_of_le_zero ((le_high u i).trans_eq h)
  · rintro rfl
    simp [high]

theorem high_ge (hk : 0 < k) : k ≤ high u ↔ ∃ i, k ≤ u i := by
  cases k with
  | zero => omega
  | succ k => simp [high]

def flag (H : Prop) : ℝ := if H then 1 else 0

theorem flag_bounds (H : Prop) : flag H ∈ Set.Icc (0:ℝ) 1 := by
  unfold flag
  split <;> constructor <;> norm_num

theorem flag_and (H G : Prop) : flag (H ∧ G) = flag H * flag G := by
  by_cases h : H <;> simp [flag,h]

theorem flag_not (H : Prop) : flag (¬H) = 1 - flag H := by
  by_cases h : H <;> simp [flag,h]

theorem prod_flag {α : Type*} (S : Finset α) (H : α → Prop) :
    (∏ i ∈ S, flag (H i)) = flag (∀ i ∈ S, H i) := by
  induction S using Finset.induction_on with
  | empty => simp [flag]
  | @insert a S ha ih =>
    rw [prod_insert ha,ih,←flag_and]
    simp

def AtLeast {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (p k z : ℕ) : Prop :=
  ∃ i, (p:ℤ)^k ∣ value P s z i

def Cell {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (u : ι → ℕ) (z : ℕ) : Prop :=
  ∀ i, (p:ℤ)^u i ∣ value P s z i ∧ ¬(p:ℤ)^(u i+1) ∣ value P s z i

omit [Fintype ι] in
theorem divides_value (hp : p.Prime) (hz : Good P s z) (i : ι) :
    (p:ℤ)^k ∣ value P s z i ↔ k ≤ order P s z p i := by
  rw [← Nat.cast_pow, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (hz i))

omit [Fintype ι] in
theorem cell_iff (hp : p.Prime) (hz : Good P s z) :
    Cell P s p u z ↔ order P s z p = u := by
  rw [Cell,funext_iff]
  exact forall_congr' fun i ↦ by
    rw [divides_value hp hz,divides_value hp hz]
    omega

theorem atLeast_iff (hp : p.Prime) (hz : Good P s z) (hk : 0 < k) :
    AtLeast P s p k z ↔ k ≤ high (order P s z p) := by
  rw [AtLeast,high_ge hk]
  exact exists_congr fun i ↦ divides_value hp hz i

omit [Fintype ι] in
theorem cell_zero :
    Cell P s p 0 z ↔ ¬AtLeast P s p 1 z := by
  simp [Cell,AtLeast]

omit [Fintype ι] in
theorem cell_good (h : Cell P s p u z) : Good P s z := by
  intro i he
  exact (h i).2 (he ▸ dvd_zero _)

end
end
end PolynomialVisits.Valuations
