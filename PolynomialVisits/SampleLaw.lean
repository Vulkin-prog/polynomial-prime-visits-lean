module

public import PolynomialVisits.SublistLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discrete interval sampling and its marginal on each list -/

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

def uniform (S : Finset ℕ) (z : ℕ) : ℝ := flag (z ∈ S) / S.card

theorem uniform_prob (S : Finset ℕ) (H : ℕ → Prop) :
    prob (uniform S) H = average S (fun z ↦ flag (H z)) := by
  rw [prob,tsum_eq_sum (s := S),average,sum_div]
  · exact sum_congr rfl fun z hz ↦ by
      by_cases hh : H z <;> simp [part,uniform,flag,hh,hz]
  exact fun z hz ↦ by simp [part,uniform,flag,hz]

theorem uniform_nonneg (S : Finset ℕ) (z : ℕ) : 0 ≤ uniform S z :=
  div_nonneg (flag_bounds _).1 (Nat.cast_nonneg _)

theorem uniform_sum (h : 0 < S.card) : HasSum (uniform S) 1 := by
  have he : ∑ z ∈ S, uniform S z = 1 := by
    have hh := (Nat.cast_pos.mpr h : (0:ℝ) < S.card)
    rw [sum_congr rfl (g := fun _ ↦ (1:ℝ) / S.card)
      (fun z hz ↦ show uniform S z = _ by simp [uniform,flag,hz])]
    simp [hh.ne']
  exact he ▸ hasSum_sum_of_ne_finset_zero (s := S) (f := uniform S)
    (fun z hz ↦ by simp [uniform,flag,hz])

theorem uniform_weight (h : 0 < S.card) : Weight (uniform S) :=
  Weight.of_sum (uniform_nonneg S) (uniform_sum h)

omit [Fintype ι] in
theorem interval_list (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ) (S : Finset ℕ)
    (v : ℕ → ι → ℕ) (T : Finset ℕ) (a : T → ι → ℕ) :
    total (uniform (conditioned P s N S v)) (listing P s T) a =
      afterLaw P s N S v T a := uniform_prob _ _

omit [Fintype ι] in
theorem project_listing (h : T ⊆ W) (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ) :
    project h (listing P s W z) = listing P s T z := rfl

end
end
end PolynomialVisits.Valuations
