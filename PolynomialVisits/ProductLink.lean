module

public import PolynomialVisits.PrimeLink
public import PolynomialVisits.Glue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independently coupling all primes to a product of Poisson vectors -/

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

theorem single_event {α κ : Type*} [Fintype κ] {m : κ → α → ℝ}
    (hw : ∀ i, Weight (m i)) (hs : ∀ i, HasSum (m i) 1) (j : κ) (E : α → Prop) :
    prob (fun x : κ → α ↦ ∏ i, m i (x i)) (fun x ↦ E (x j)) = prob (m j) E := by
  let f (i : κ) (a : α) := m i a * (if i = j then flag (E a) else 1)
  have he (i) : HasSum (f i) (if i = j then prob (m j) E else 1) := by
    by_cases h : i = j
    · subst i
      rw [ite_eq_left rfl]
      refine ((hw j).event E).congr_fun fun a ↦ ?_
      by_cases h : E a <;> simp [h,f,flag,part]
    simpa [f,h] using hs i
  have hn (i a) : 0 ≤ f i a :=
    mul_nonneg ((hw i).pos a) (by split <;> simp [(flag_bounds _).1])
  have ht := pi_mass hn he
  rw [prod_ite_eq',ite_eq_left (mem_univ _)] at ht
  apply HasSum.tsum_eq
  refine ht.congr_fun fun x ↦ ?_
  simp only [f,prod_mul_distrib,prod_ite_eq',mem_univ,↓reduceIte]
  by_cases h : E (x j) <;> simp [part,flag,h]

def poissonArray (P : ι → ℤ[X]) (W : Finset ℕ) (b : W → ι → ℕ) :=
  ∏ p : W, poissonList P p (b p)

def combined (R : ∀ p : W, Link P s p) :
    Allocation (distribution P s W) (poissonArray P W) where
  left _ := 0
  right _ := 0
  flow a b := ∏ p : W, (R p).plan.flow (a p) (b p)
  lw := ⟨fun _ ↦ le_rfl,summable_zero⟩
  rw := ⟨fun _ ↦ le_rfl,summable_zero⟩
  pos a b := prod_nonneg fun p _ ↦ (R p).plan.pos _ _
  row a := by
    rw [sub_zero]
    exact pi_mass (ι := W) (α := ι → ℕ)
      (u := fun p u ↦ (R p).plan.flow (a p) u) (v := fun p ↦ exactMass P s p (a p))
      (fun p u ↦ (R p).plan.pos (a p) u) (fun p ↦ (R p).row (a p))
  col b := by
    rw [sub_zero]
    exact pi_mass (ι := W) (α := ι → ℕ)
      (u := fun p u ↦ (R p).plan.flow u (b p)) (v := fun p ↦ poissonList P p (b p))
      (fun p u ↦ (R p).plan.pos u (b p)) (fun p ↦ (R p).col (b p))

theorem combined_full (R : ∀ p : W, Link P s p) : (combined R).Complete :=
  ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem site_event (H : RootLimit P C) (hp : ∀ p ∈ W, p.Prime)
    (R : ∀ p : W, Link P s p) (q : W) (F : (ι → ℕ) × (ι → ℕ) → Prop) :
    prob (combined R).law (fun z ↦ F (z.1 q,z.2 q)) = prob (R q).plan.law F := by
  let e := Equiv.arrowProdEquivProdArrow W (fun _ ↦ ι → ℕ) (fun _ ↦ ι → ℕ)
  unfold prob
  rw [← e.tsum_eq]
  exact single_event (m := fun p : W ↦ (R p).plan.law) (fun p ↦ (R p).local_weight H (hp _ p.2))
    (fun p ↦ (R p).local_law H (hp _ p.2)) q F

end
end
end PolynomialVisits.Valuations
