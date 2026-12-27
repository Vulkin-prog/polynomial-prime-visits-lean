module

public import PolynomialVisits.InitialSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small-prime square condition and the two universal removal estimates -/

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

open Relative
variable {η C A δ : ℝ} {d p K : ℕ} {g : ℕ → ℝ}
open ArithmeticFunction

theorem low_early (hx : 0 < x) (j n : ℕ) :
    low x j n = ∑ p ∈ early x j, n.factorization p := by
  refine sum_subset ?_ ?_
  · intro p h
    obtain ⟨hp,he⟩ := mem_filter.mp h
    exact (mem_early hx).mpr ⟨(Nat.mem_primeFactors.mp hp).1,le_of_not_gt he⟩
  intro p hp he
  exact outside_support fun h ↦ he (mem_filter.mpr ⟨h,not_lt.mpr ((mem_early hx).mp hp).2⟩)

def truncated (x : ℝ) (j m : ℕ) := ∀ p ∈ early x j, ¬p^2 ∣ m

def truncatedWeight (P : ℤ[X]) (x : ℝ) (j n : ℕ) :=
  (flag (truncated x j (sizeValue P n)):ℂ)

def firstTwo (k : ℕ) := flag (¬2 ≤ k) * (-1:ℝ)^k

theorem signed_first : SignedTest firstTwo := by
  refine ⟨fun k ↦ ?_,by norm_num [firstTwo,flag],by norm_num [firstTwo,flag]⟩
  by_cases h : 2 ≤ k <;> simp [firstTwo,h,flag]

theorem signed_all : SignedTest (fun k ↦ (-1:ℝ)^k) :=
  ⟨by simp,by simp,by simp⟩

theorem signed_all_eq (P : ℤ[X]) (hx : 0 < x) (j n : ℕ) :
    (signed P x j (fun k ↦ (-1:ℝ)^k) n:ℂ) = sign (smallSign P x j n) := by
  rw [low_eq,parity,low_early hx,signed,←Finset.prod_pow_eq_pow_sum]
  push_cast
  rfl

theorem signed_first_eq (hx : 0 < x) (hn : sizeValue P n ≠ 0) (j : ℕ) :
    (signed P x j firstTwo n:ℂ) =
      truncatedWeight P x j n * sign (smallSign P x j n) := by
  rw [←signed_all_eq P hx,signed,signed]
  simp only [firstTwo,prod_mul_distrib,prod_flag,Complex.ofReal_mul]
  have he : (∀ p ∈ early x j, ¬2 ≤ (sizeValue P n).factorization p) ↔
      truncated x j (sizeValue P n) := by
    exact forall_congr' fun p ↦ forall_congr' fun hp ↦
      not_congr (((mem_early hx).mp hp).1.pow_dvd_iff_le_factorization hn).symm
  rw [he,truncatedWeight]

def initialMean (P : ℤ[X]) (x η : ℝ) (j : ℕ) (W a : ℕ → ℂ) :=
  complexMean (dyad x) (fun n ↦ W n * sign (smallSign P x j n) *
    initialSum x η j a (sizeValue P n))

theorem removed (hP : Regular P) (hη : 0 < η) (ha : 0 < A) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ x : ℝ in atTop, ∀ a, moderate A a →
      ‖initialMean P x η j (fun _ ↦ 1) a‖ ≤ discard η j ∧
      ‖initialMean P x η j (truncatedWeight P x j) a‖ ≤ discard η j := by
  filter_upwards [initial_bound hP hη ha] with j hj
  filter_upwards [hj,eventually_gt_atTop (0:ℝ),eventual_value hP.ne] with x hx hx' hn
  intro a ha'
  refine ⟨by simpa only [initialMean,one_mul,signed_all_eq P hx'] using hx a ha' _ signed_all,?_⟩
  refine le_trans (le_of_eq ?_) (hx a ha' _ signed_first)
  unfold initialMean complexMean
  congr 2
  exact sum_congr rfl fun n h ↦ by
    simp only [signed_first_eq hx' (show sizeValue P n ≠ 0 from Int.natAbs_ne_zero.mpr (hn n h))]

end Signs

end
end
end PolynomialVisits
