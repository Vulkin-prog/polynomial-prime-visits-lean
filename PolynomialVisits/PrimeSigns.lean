module

public import PolynomialVisits.SignSetting
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact arithmetic partition into small and large prime factors -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open ArithmeticFunction

def low (x : ℝ) (j n : ℕ) :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬cutAt x j < p), n.factorization p

def above (x : ℝ) (j n : ℕ) :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ cutAt x j < p), n.factorization p

def largeCount (P : ℤ[X]) (x : ℝ) (j n : ℕ) := above x j (sizeValue P n)

def smallSign (P : ℤ[X]) (x : ℝ) (j n : ℕ) : Bool :=
  decide (¬Even (low x j (sizeValue P n)))

theorem small_pos (P : ℤ[X]) (x : ℝ) (j n : ℕ) :
    smallSign P x j n = false ↔ Even (low x j (sizeValue P n)) := by
  simp [smallSign]

theorem low_eq (P : ℤ[X]) (x : ℝ) (j n : ℕ) :
    sign (smallSign P x j n) = parity (low x j (sizeValue P n)) := by
  unfold parity
  by_cases h : Even (low x j (sizeValue P n))
  · rw [(small_pos ..).mpr h,h.neg_one_pow]
    rfl
  rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]
  simp [smallSign,h,sign]

theorem low_add (x : ℝ) (j n : ℕ) : low x j n + above x j n = cardFactors n := by
  rw [add_comm,low,above,sum_filter_add_sum_filter_not,cardFactors_eq_sum_factorization,
    Finsupp.sum,Nat.support_factorization]

theorem high_eq (hx : 0 < x) (hb : (n:ℝ) ≤ exp (log x * B)) (j : ℕ) :
    above x j n = ∑ p ∈ observed (log x) j B, n.factorization p := by
  unfold above
  refine sum_subset ?_ ?_
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hu,hd,hn⟩ := Nat.mem_primeFactors.mp hp
    exact mem_observed.mpr ⟨hu,by rwa [exp_log hx],
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)).trans hb⟩
  intro p hp he
  obtain ⟨hu,hh,_⟩ := mem_observed.mp hp
  rw [exp_log hx] at hh
  by_contra hn
  exact he (mem_filter.mpr ⟨Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hn,hh⟩)

theorem translated_count (hx : 0 < x)
    (hb : ∀ n ∈ dyad x, (sizeValue P n:ℝ) ≤ exp (log x * B))
    (j : ℕ) (ha : n ∈ range (dyad x).card) :
    counts (singlePoly P) (shiftsAt x) (log x) B (fun _ ↦ true) j n =
      largeCount P x j (origin x n) := by
  rw [largeCount,high_eq hx (hb _ (in_interval ha))]
  simp [counts,raw,count,Valuations.order,eval_origin,sizeValue]

def full (P : ℤ[X]) (W : ℕ → ℂ) (n : ℕ) := W n * liouville (sizeValue P n)

def squareWeight (P : ℤ[X]) (n : ℕ) := (moebius (sizeValue P n):ℂ)^2

theorem full_square (P : ℤ[X]) (n : ℕ) :
    full P (squareWeight P) n = (moebius (sizeValue P n):ℂ) := by
  rw [full,squareWeight]
  by_cases hs : Squarefree (sizeValue P n)
  · rw [←Int.cast_pow,moebius_sq_eq_one_of_squarefree hs,Int.cast_one,one_mul,
      liouville_apply (Squarefree.ne_zero hs),moebius_apply_of_squarefree hs]
  simp [moebius_eq_zero_of_not_squarefree hs]

theorem square_bound (P : ℤ[X]) (n : ℕ) : ‖squareWeight P n‖ ≤ 1 := by
  rw [squareWeight,←Int.cast_pow]
  by_cases hs : Squarefree (sizeValue P n)
  · simp [moebius_sq_eq_one_of_squarefree hs]
  simp [moebius_eq_zero_of_not_squarefree hs]

theorem full_bound (P : ℤ[X]) (hW : ∀ a ∈ E, ‖W a‖ ≤ 1) : ∀ n ∈ E, ‖full P W n‖ ≤ 1 := by
  intro n hn
  by_cases he : sizeValue P n = 0
  · simp [full,he]
  simpa [full,liouville_apply he] using hW n hn

theorem carries (hn : ∀ n ∈ dyad x, P.eval (n:ℤ) ≠ 0) (W : ℕ → ℂ) :
    Carries (dyad x) (largeCount P x) W (full P W) (smallSign P x) (indices x) := by
  intro j _ n h
  have he : sizeValue P n ≠ 0 := by simpa [sizeValue] using hn n h
  rw [full,liouville_apply he,←low_add x j,low_eq,largeCount,parity,parity,pow_add]
  push_cast
  ring

end
end
end PolynomialVisits.Signs
