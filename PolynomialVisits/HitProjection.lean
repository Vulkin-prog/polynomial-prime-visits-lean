module

public import PolynomialVisits.CumulantBound
public import PolynomialVisits.PoissonAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact local marginals without excluding primes in the resultant -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {E : Finset ℕ} {v : ℕ → ι → ℕ} {z : ℕ}
  {e b : T → ℕ} (hp : ∀ p ∈ T, p.Prime)

variable (H : RootLimit P C) (h : Inside L t m θ R δ) (hp₁ : p.Prime)
  (hot : cutAt (exp L) t < (p:ℝ)) (hd : Carrier P s d)
  {ξ : ι → ℝ} {Y U D : ℝ} {f : (ι → ℕ) → ℝ}

include H hp₁ in
theorem RootLimit.hit_identity (s : ι → ℤ) (i : ι) :
    HasSum (fun u ↦ exactMass P s p u * flag (1 ≤ u i)) (hitRate P p i:ℝ) := by
  let g (u : ι → ℕ) := exactMass P s p u * flag (1 ≤ u i)
  have he := H.exact_law hp₁ s
  have hh : Summable g := Summable.of_nonneg_of_le
    (fun u ↦ mul_nonneg (exact_nonneg hp₁ P s u) (flag_bounds _).1)
    (fun u ↦ mul_le_of_le_one_right (exact_nonneg hp₁ P s u) (flag_bounds _).2) he.summable
  have hl (r : ℝ) (hr : 0 ≤ r) :
      1 + (r-1) * (∑' u, g u) ≤ 1 + (r-1) * (hitRate P p i:ℝ) := by
    have hu := finite_moment (Weight.of_sum (exact_nonneg hp₁ P s) he)
      (fun u ↦ hitTest_nonneg hr (1 ≤ u i)) (finite_test hp₁ hr P s i)
    have h' := (he.add (hh.hasSum.mul_left (r-1))).tsum_eq
    rw [←h']
    refine le_trans (le_of_eq ?_) hu.2
    exact tsum_congr fun u ↦ by simp only [hitTest,g]; ring
  have he' : (∑' u, g u) = (hitRate P p i:ℝ) :=
    by linarith only [hl 2 (by norm_num),hl 0 le_rfl]
  exact he' ▸ hh.hasSum

def linearHits (ξ : ι → ℝ) (u : ι → ℕ) := ∑ i, flag (1 ≤ u i) * ξ i

def weightedRate (P : ι → ℤ[X]) (p : ℕ) (ξ : ι → ℝ) :=
  ∑ i, (hitRate P p i:ℝ) * ξ i

include H hp₁ in
theorem RootLimit.linearHits_sum (s : ι → ℤ) (ξ : ι → ℝ) :
    HasSum (fun u ↦ exactMass P s p u * linearHits ξ u) (weightedRate P p ξ) := by
  simp only [linearHits,mul_sum,←mul_assoc]
  exact hasSum_sum (s := univ) (fun i _ ↦ (H.hit_identity hp₁ s i).mul_right (ξ i))

theorem exact_witness (he : exactMass P s p u ≠ 0) : ∃ z, Cell P s p u z := by
  by_contra! h
  simp [exactMass,density,flag,h] at he

theorem single_support (hSep : separated P s p) (he : exactMass P s p u ≠ 0)
    (hu : high u = 1) (hp' : p.Prime) : ∃ i, u = firstHit i := by
  obtain ⟨z,hz⟩ := exact_witness he
  obtain ⟨i,hi⟩ := (high_ge one_pos).mp hu.ge
  refine ⟨i,funext fun j ↦ ?_⟩
  have hj := (le_high u j).trans hu.le
  by_cases hji : j = i
  · subst j
    simp [firstHit,le_antisymm hj hi]
  have h₀ : ¬1 ≤ u j := fun hh ↦ hji (hSep z j i
    ((hit_equiv hp' hz j).mp hh) ((hit_equiv hp' hz i).mp hi))
  simp [firstHit,hji,Nat.eq_zero_of_not_pos h₀]

@[simp] theorem linearHits_unit (ξ : ι → ℝ) (i : ι) : linearHits ξ (firstHit i) = ξ i := by
  rw [linearHits,sum_eq_single_of_mem i (mem_univ i)]
  · simp [firstHit,flag]
  intro j _ hj
  simp [firstHit,hj,flag]

@[simp] theorem score_unit (m : ι → Bool) (p : ℕ) (i : ι) (ξ : ι → ℝ) :
    toRealVec (score m p (firstHit i)) ⬝ᵥ ξ = ξ i := by
  rw [dotProduct,sum_eq_single_of_mem i (mem_univ i)]
  · simp [toRealVec,score,firstHit,count]
  intro j _ hj
  simp [toRealVec,score,firstHit,hj,count]

end Valuations

end
end
end PolynomialVisits
