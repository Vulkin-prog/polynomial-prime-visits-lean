module

public import PolynomialVisits.PrimeMatching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact one-sided mismatch law and its super-exponential upper bound -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {R : Matched P s E W}

def disagree {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (h : T ⊆ W)
    (z : ℕ × (W → ι → ℕ)) := listing P s T z.1 ≠ project h z.2

theorem Matched.weight (R : Matched P s E W) : Weight R.plan.law :=
  R.plan.weight (uniform_weight R.positive)

theorem Matched.law_sum (R : Matched P s E W) : HasSum R.plan.law 1 := by
  have he := R.full.sum (uniform_weight R.positive)
  rwa [(uniform_sum R.positive).tsum_eq] at he

theorem Matched.first (R : Matched P s E W) (A : ℕ → Prop) :
    prob R.plan.law (fun z ↦ A z.1) = average E (fun n ↦ flag (A n)) :=
  (R.full.left_event (uniform_weight R.positive) A).trans (uniform_prob _ _)

theorem Matched.second (R : Matched P s E W) (A : (W → ι → ℕ) → Prop) :
    prob R.plan.law (fun z ↦ A z.2) = prob (distribution P s W) A :=
  R.full.right_event (uniform_weight R.positive) A

/-- (defect), conditional on the selected configuration of small primes. -/
theorem Matched.defect (R : Matched P s (conditioned P s N S v) W)
    (hl : RootLimit P C) (h : T ⊆ W) (ht : initial T W) (a : T → ι → ℕ) :
    prob R.plan.law (fun z ↦ disagree P s h z ∧ project h z.2 = a) =
      max (distribution P s T a - afterLaw P s N S v T a) 0 := by
  have he := (R.saturates T h ht).defect R.full (uniform_weight R.positive) a
  rw [hl.project_list R.prime h,interval_list] at he
  exact he

omit [Fintype ι] in
theorem after_nonneg (a : T → ι → ℕ) :
    0 ≤ afterLaw P s N S v T a :=
  div_nonneg (sum_nonneg fun _ _ ↦ (flag_bounds _).1) (Nat.cast_nonneg _)

variable (H : Prescription P s S v N C σ L K u₀)
include H

theorem Prescription.defect_upper (hp : ∀ p ∈ T, p.Prime)
    (hb : ∀ p ∈ T, log p ≤ L/u₀) (hs : Disjoint T S) (a : T → ι → ℕ) :
    max (distribution P s T a - afterLaw P s N S v T a) 0 ≤
      44 * loss (σ/2000) u₀ * distribution P s T a +
      distribution P s T a * flag (exp (σ*L/100) < (bill a:ℝ)) := by
  have hd := distribution_nonneg hp P s a
  have h₀ : 0 ≤ 44 * loss (σ/2000) u₀ * distribution P s T a := by
    unfold loss; positivity
  refine max_le ?_ (add_nonneg h₀ (mul_nonneg hd (flag_bounds _).1))
  by_cases ha : exp (σ*L/100) < (bill a:ℝ)
  · rw [flag,ite_eq_left ha,mul_one]
    linarith [after_nonneg (P := P) (s := s) (N := N) (S := S) (v := v) a]
  rw [flag,ite_eq_right ha,mul_zero,add_zero]
  linarith [(abs_le.mp (H.conditional_cell hp hb hs a (le_of_not_gt ha))).1]

/-- (Eun), for every initial sublist in range, using only the model tail. -/
theorem Prescription.mismatch (R : Matched P s (conditioned P s N S v) W)
    (h : T ⊆ W) (ht : initial T W)
    (hb : ∀ p ∈ T, log p ≤ L/u₀) (hs : Disjoint T S) :
    prob R.plan.law (disagree P s h) ≤ 45 * loss (σ/2000) u₀ := by
  have hp : ∀ p ∈ T, p.Prime := fun p hp ↦ R.prime p (h hp)
  have he := event_partition R.weight (disagree P s h) (fun z ↦ project h z.2)
  have hm := H.scale.roots.model_law hp s
  have hu := (hm.mul_left (44 * loss (σ/2000) u₀)).add
    (has_tail hm (distribution_nonneg hp P s) (exp (σ*L/100)))
  have hh := hasSum_le (fun a ↦
    (R.defect H.scale.roots h ht a).trans_le (H.defect_upper hp hb hs a)) he hu
  linarith [H.scale.roots.model_tail H.regime hp hb s]

theorem Prescription.matched (hp : ∀ p ∈ W, p.Prime) :
    Nonempty (Matched P s (conditioned P s N S v) W) :=
  H.scale.roots.match_primes hp H.exists_cell s

end
end
end PolynomialVisits.Valuations
