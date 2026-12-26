module

public import PolynomialVisits.ConditionMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative cell errors on a disjoint set of primes after conditioning -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}

def afterLaw {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ) (S : Finset ℕ)
    (v : ℕ → ι → ℕ) (T : Finset ℕ) (a : T → ι → ℕ) :=
  average (conditioned P s N S v) (fun z ↦ flag (listing P s T z = a))

def merge {ι : Type*} (T : Finset ℕ) (a : T → ι → ℕ) (v : ℕ → ι → ℕ) (p : ℕ) :=
  if p ∈ T then extend a p else v p

omit [Fintype ι] in
theorem merge_product {α : Type*} [CommMonoid α] (f : ℕ → (ι → ℕ) → α)
    (hs : Disjoint T S) (a : T → ι → ℕ) (v : ℕ → ι → ℕ) :
    ∏ p ∈ T ∪ S, f p (merge T a v p) =
      (∏ p ∈ T, f p (extend a p)) * (∏ p ∈ S, f p (v p)) := by
  rw [prod_union hs]
  congr 1
  · exact prod_congr rfl fun p hp ↦ by simp only [merge,ite_eq_left hp]
  · exact prod_congr rfl fun p hp ↦ by
      simp only [merge,ite_eq_right (disjoint_right.mp hs hp)]

omit [Fintype ι] in
theorem merge_prescribe (hp : ∀ p ∈ T, p.Prime) (hq : ∀ p ∈ S, p.Prime)
    (hs : Disjoint T S) (a : T → ι → ℕ) (v : ℕ → ι → ℕ) (hz : Good P s z) :
    flag (listing P s T z = a) * flag (∀ p ∈ S, order P s z p = v p) =
      prescribe P s (T ∪ S) (merge T a v) z := by
  rw [prescribe,merge_product (fun p u ↦ flag (Cell P s p u z)) hs,
    ←prescribe,←prescribe,prescribe_iff hp hz,prescribe_iff hq hz]
  congr 2
  rw [funext_iff]
  unfold listing
  exact propext ⟨fun h p hp ↦ by simpa [extend,hp] using h ⟨p,hp⟩,
    fun h p ↦ by simpa [extend,p.2] using h p p.2⟩

variable (H : Prescription P s S v N C σ L K u₀)
include H

theorem Prescription.after_law (T : Finset ℕ) :
    HasSum (afterLaw P s N S v T) 1 :=
  empirical_law (listing P s T) H.exists_cell

theorem Prescription.conditional_cell
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (hs : Disjoint T S) (a : T → ι → ℕ) (ha : (bill a:ℝ) ≤ exp (σ*L/100)) :
    |afterLaw P s N S v T a - distribution P s T a| ≤
      44 * loss (σ/2000) u₀ * distribution P s T a := by
  have hc : (cost (T ∪ S) (merge T a v):ℝ) ≤ exp (σ*L/50) := by
    rw [cost,merge_product (fun p u ↦ p ^ high u) hs,←cost,←cost,cost_extend,Nat.cast_mul]
    refine (mul_le_mul ha H.budget (by positivity) (exp_pos _).le).trans_eq ?_
    rw [←exp_add]; congr 1; ring
  have h₁ : ∀ p ∈ T ∪ S, p.Prime :=
    fun p h ↦ (mem_union.mp h).elim (hp p) (H.prime p)
  have h₂ : ∀ p ∈ T ∪ S, log p ≤ L/u₀ :=
    fun p h ↦ (mem_union.mp h).elim (hb p) (H.size p)
  have he := H.scale.cell H.interval H.threshold H.level h₁ h₂ hc s
  rw [model,merge_product (exactMass P s) hs,←model,←model,model_extend] at he
  apply H.reduce (distribution_nonneg hp P s a)
  convert he using 3
  unfold average
  congr 1
  exact sum_congr rfl fun z hz ↦ merge_prescribe hp H.prime hs a v (mem_filter.mp hz).2

theorem Prescription.conditional_tail
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀) (hs : Disjoint T S) :
    tailMass (exp (σ*L/100)) (afterLaw P s N S v T) ≤ 45 * loss (σ/2000) u₀ := by
  have ha (a : T → ι → ℕ) : 0 ≤ afterLaw P s N S v T a :=
    div_nonneg (sum_nonneg fun _ _ ↦ (flag_bounds _).1) (Nat.cast_nonneg _)
  have he := H.scale.roots.model_tail H.regime hp hb s
  have ht := transfer_tail (H.after_law T) ha
    (H.scale.roots.model_law hp s) (distribution_nonneg hp P s)
    (show 0 ≤ 44 * loss (σ/2000) u₀ by unfold loss; positivity)
    (H.conditional_cell hp hb hs)
  linarith

end
end
end PolynomialVisits.Valuations
