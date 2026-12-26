module

public import PolynomialVisits.ExceptionalPrimes
public import PolynomialVisits.EuclideanShift
public import PolynomialVisits.CountLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting prime divisors with or without multiplicities, coordinate by coordinate -/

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
variable {R : Matched P s E W} {G : WithCounts R}
variable {m : ι → Bool} {z : Space ι W}

def count (m : Bool) (x : ℕ) := if m then x else min x 1

def score {ι : Type*} (m : ι → Bool) (_ : ℕ) (u : ι → ℕ) (i : ι) : ℤ :=
  count (m i) (u i)

def actual {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ)
    (m : ι → Bool) (z : Space ι W) :=
  cutSum L t (score m) (listing P s W z.1.1)

def simulated {ι : Type*} (L t : ℝ) (m : ι → Bool) (z : Space ι W) :=
  cutSum L t (score m) z.1.2

def sitesAt {ι : Type*} (L t : ℝ) (i : ι) (a : ListSpace ι W) : ℕ :=
  ∑ p : W, if cutAt (exp L) t < p.val then a p i else 0

def poissonAt {ι : Type*} (L t : ℝ) (z : Space ι W) (i : ι) :=
  sitesAt L t i z.2.2

def shift (P : ι → ℤ[X]) (s : ι → ℤ) (L M : ℝ) (m : ι → Bool) (z : Space ι W) :=
  if discrepancy P s z.1 ≤ M^2 then gap P s L M (score m) z.1 else 0

theorem count_lipschitz (m : Bool) (a b : ℕ) :
    |(count m a:ℝ) - count m b| ≤ |(a:ℝ) - b| := by
  cases m with
  | true => simp [count]
  | false =>
    simp only [count,Bool.false_eq_true,↓reduceIte,Nat.cast_min]
    rw [abs_le,min_def,min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self ((a:ℝ)-b),neg_le_abs ((a:ℝ)-b),abs_nonneg ((a:ℝ)-b)]

omit [Fintype ι] in
theorem score_lip (m : ι → Bool) (p : ℕ) (a b : ι → ℕ) (i : ι) :
    |((score m p a i:ℤ):ℝ) - score m p b i| ≤ |(a i:ℝ) - b i| := by
  simp only [score,Int.cast_natCast]
  exact count_lipschitz _ _ _

theorem gap_le (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ)
    (m : ι → Bool) (z : ℕ × ListSpace ι W) :
    (length₁ (gap P s L t (score m) z):ℝ) ≤ discrepancy P s z := by
  let a := listing P s W z.1
  rw [length₁,Nat.cast_sum,discrepancy,distance,sum_comm (s := (univ : Finset W))]
  refine sum_le_sum fun i _ ↦ ?_
  rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,gap,cutSum,cutSum,←sum_sub_distrib,
    Finset.sum_apply,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ ?_)
  split
  · simp only [Pi.sub_apply,Int.cast_sub]
    exact score_lip m p (a p) _ i
  simp

theorem score_regular (m : ι → Bool) (p : ℕ) (a b : ι → ℕ) (hr : ¬rare (a,b)) :
    score m p a = asInt b := by
  have hh : a = b ∧ high a ≤ 1 := by simpa [rare] using hr
  rw [←hh.1]
  funext i
  simp [score,count,asInt,min_eq_left ((le_high _ _).trans hh.2)]

theorem simulated_eq (G : WithCounts R) (z : Space ι W) (hz : G.law z ≠ 0)
    (m : ι → Bool) (hh : ¬WithCounts.issue (observed L t B) z)
    (hw : ∀ p ∈ W, p.Prime ∧ (p:ℝ) ≤ exp (L*B)) :
    simulated L t m z = asInt (poissonAt L t z) := by
  funext i
  rw [simulated,cutSum,Finset.sum_apply,asInt,poissonAt,sitesAt,Nat.cast_sum,G.support z hz]
  refine sum_congr rfl fun p _ ↦ ?_
  split
  · rename_i h
    obtain ⟨hp,hq⟩ := hw _ p.2
    rw [score_regular _ _ _ (z.2.2 p) (fun h' ↦ hh
      ⟨p,mem_observed.mpr ⟨hp,h,hq⟩,h'⟩)]
    rfl
  simp

end
end
end PolynomialVisits.Valuations
