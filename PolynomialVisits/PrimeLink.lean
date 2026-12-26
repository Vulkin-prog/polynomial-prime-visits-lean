module

public import PolynomialVisits.PoissonAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Maximal coupling for one prime and a uniform bound at exceptional primes -/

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

def linkCost (ι : Type*) [Fintype ι] (C : ℝ) :=
  ((Fintype.card ι:ℝ) * C)^2 + (Fintype.card ι:ℝ) * C

theorem RootLimit.exact_weight (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ) :
    Weight (exactMass P s p) := Weight.of_sum (exact_nonneg hp P s) (H.exact_law hp s)

structure Link (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) where
  plan : Allocation (exactMass P s p) (poissonList P p)
  maximal : Maximal plan

theorem RootLimit.link (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ) :
    Nonempty (Link P s p) := by
  obtain ⟨R,hR⟩ := maximal_exists (H.exact_weight hp s)
    (Weight.of_sum (poissonWeight_nonneg (hitRate P p)) (poissonWeight_hasSum _))
    ((H.exact_law hp s).tsum_eq.trans (poissonWeight_hasSum _).tsum_eq.symm)
  exact ⟨R,hR⟩

variable (R : Link P s p) (H : RootLimit P C) (hp : p.Prime)
include H hp

theorem Link.exceptional :
    prob R.plan.law rare ≤ linkCost ι C / p := by
  have he := R.maximal.failed (H.exact_weight hp s) (H.exact_law hp s) rare {0}
    (by simp [rare,high_zero.mpr rfl])
  rw [sum_singleton] at he
  refine le_trans (by linarith [match_empty P s hp,H.total_le hp] :
    prob R.plan.law rare ≤ Fintype.card ι*C / p) ?_
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (Nat.cast_nonneg _)

theorem Link.regular (hs : separated P s p) :
    prob R.plan.law rare ≤ linkCost ι C / p^2 := by
  have he := R.maximal.failed (H.exact_weight hp s) (H.exact_law hp s)
    rare (singletons ι) no_rare
  rw [sum_singletons] at he
  have hh := sum_le_sum (s := univ) (fun i _ ↦ H.match_single hp hs i)
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,sum_const,card_univ,nsmul_eq_mul] at hh
  have hn := hitTotal_nonneg P p
  have ht := pow_le_pow_left₀ hn (H.total_le hp) 2
  rw [div_pow] at ht
  rw [linkCost,add_div,mul_div_assoc (Fintype.card ι:ℝ) C]
  have hm := match_empty P s hp
  unfold hitTotal at *
  linarith

theorem Link.local_law : HasSum R.plan.law 1 := by
  have he := R.maximal.1.sum (H.exact_weight hp s)
  rwa [(H.exact_law hp s).tsum_eq] at he

theorem Link.local_weight : Weight R.plan.law := R.plan.weight (H.exact_weight hp s)

omit H hp in
theorem Link.row (a : ι → ℕ) :
    HasSum (R.plan.flow a) (exactMass P s p a) := by
  have he := R.plan.row a
  rwa [R.maximal.1.1,sub_zero] at he

omit H hp in
theorem Link.col (b : ι → ℕ) :
    HasSum (fun a ↦ R.plan.flow a b) (poissonList P p b) := by
  have he := R.plan.col b
  rwa [R.maximal.1.2,sub_zero] at he

end
end
end PolynomialVisits.Valuations
