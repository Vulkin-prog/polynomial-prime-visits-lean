module

public import PolynomialVisits.LocalRoots
public import PolynomialVisits.MaximalCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A local Poisson approximation, simultaneous for both counting conventions -/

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

def rare {ι : Type*} [Fintype ι] (z : (ι → ℕ) × (ι → ℕ)) :=
  z.1 ≠ z.2 ∨ 1 < high z.1

def poissonList (P : ι → ℤ[X]) (p : ℕ) := poissonWeight (hitRate P p)

theorem poisson_empty (P : ι → ℤ[X]) (p : ℕ) :
    poissonList P p 0 = exp (-hitTotal P p) := by
  simp [poissonList,poissonWeight,mass,hitTotal,←sum_neg_distrib,exp_sum]

theorem poisson_single (P : ι → ℤ[X]) (p : ℕ) (i : ι) :
    poissonList P p (firstHit i) = exp (-hitTotal P p) * hitRate P p i := by
  rw [←poisson_empty,poissonList,poissonWeight,poissonWeight]
  have he (j : ι) : mass (hitRate P p j) (firstHit i j) =
      mass (hitRate P p j) ((0 : ι → ℕ) j) * (if j = i then (hitRate P p j:ℝ) else 1) := by
    by_cases h : j = i <;> simp [h,mass,firstHit]
  simp_rw [he,prod_mul_distrib]
  simp

theorem hitTotal_nonneg (P : ι → ℤ[X]) (p : ℕ) : 0 ≤ hitTotal P p :=
  sum_nonneg fun _ _ ↦ by positivity

theorem match_empty (P : ι → ℤ[X]) (s : ι → ℤ) (hp : p.Prime) :
    1 - hitTotal P p ≤ min (exactMass P s p 0) (poissonList P p 0) := by
  rw [poisson_empty]
  exact le_min (empty_lower hp P s) (by linarith [add_one_le_exp (-hitTotal P p)])

theorem RootLimit.match_single (H : RootLimit P C) (hp : p.Prime)
    (hs : separated P s p) (i : ι) :
    (hitRate P p i:ℝ) - ((hitRate P p i:ℝ) * hitTotal P p + C/p^2) ≤
      min (exactMass P s p (firstHit i)) (poissonList P p (firstHit i)) := by
  have ha : 0 ≤ (hitRate P p i:ℝ) := by positivity
  have he := mul_nonneg ha (hitTotal_nonneg P p)
  rw [poisson_single]
  exact le_min (by linarith [H.single_lower hp hs i])
    (by linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-hitTotal P p)) ha,
      div_nonneg H.pos (sq_nonneg (p:ℝ))])

omit [Fintype ι] in
theorem hit_injective : Function.Injective (firstHit (ι := ι)) := by
  intro i j h
  by_contra he
  have hh := congrFun h i
  simp [firstHit,he] at hh

def singletons (ι : Type*) [Fintype ι] := insert (0 : ι → ℕ) (univ.image (firstHit (ι := ι)))

theorem no_rare (u : ι → ℕ) (h : u ∈ singletons ι) : ¬rare (u,u) := by
  rcases mem_insert.mp h with rfl|h
  · simp [rare,high_zero.mpr rfl]
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simp [rare,high_firstHit]

theorem sum_singletons (f : (ι → ℕ) → ℝ) :
    ∑ a ∈ singletons ι, f a = f 0 + ∑ i, f (firstHit i) := by
  have he : (0 : ι → ℕ) ∉ univ.image firstHit := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    have hh := high_firstHit i
    rw [hi,high_zero.mpr rfl] at hh
    contradiction
  rw [singletons,sum_insert he,sum_image hit_injective.injOn]

end
end
end PolynomialVisits.Valuations
