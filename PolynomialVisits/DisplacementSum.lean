module

public import PolynomialVisits.PrimeErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform sum of square roots of the mismatch probabilities -/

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

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
  {R₀ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₀ : WithCounts R₀)
  (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
  (hb : 1 ≤ B) (hm : 32 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M)

variable {A α : ℝ} (hd : Carrier P s d) (ha : 0 ≤ A) (hr : log d ≤ A * L)

def shiftCost (ι : Type*) [Fintype ι] (C σ B A : ℝ) :=
  √(mismatchCost ι C σ B) * expSeries (tailRate ι σ B/4) +
  (√(issueCost ι C A * 3) * expSeries (1/2) + √(issueCost ι C A) * expSeries (1/6))

theorem sum_discrepancies (hα : 0 ≤ α) (hS : ∀ j ∈ S, 1 ≤ j + α ∧ (j:ℝ) + α ≤ M)
    (hz : 3/2 ≤ cutAt (exp L) M) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (f : ℕ → ℝ)
    (he : ∀ j ∈ S, f j ≤ x * normalLoss c (j+α) + y * (1/L) + y * (1/cutAt (exp L) (j+α))) :
    ∑ j ∈ S, √(f j) ≤ √x * expSeries (c/4) +
      (√(y*3) * expSeries (1/2) + √y * expSeries (1/6)) := by
  let n := ⌊M-α⌋₊
  have hn : ∀ j ∈ S, j ≤ n := fun j hj ↦ Nat.le_floor (by linarith [(hS j hj).2])
  have hl := (show 0 < 1/3*exp M by positivity).trans_le (cut_lower hz)
  have hw (j : ℕ) (hj : j ∈ S) : √(f j) ≤ √x * exp (-(c/4*(j:ℝ))) +
      (√(y*3) * exp (-(1/2*(j:ℝ))) + √y * exp (-(1/6*((n-j:ℕ):ℝ)))) := by
    obtain ⟨ht,ht'⟩ := hS j hj
    have hu := normalLoss_pos c (j+α)
    have h₁ := sqrt_decay hx (left_loss hc ht (le_add_of_nonneg_right hα))
    have h₂ : y*(1/L) ≤ y*3*exp (-(2*(1/2*(j:ℝ)))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inverse_scale hz (by linarith)) hy
    have h₃ : ((n-j:ℕ):ℝ) ≤ M-(j+α) := by
      rw [Nat.cast_sub (hn j hj)]
      linarith [show (n:ℝ) ≤ M-α from Nat.floor_le (by linarith)]
    have h₄ := sqrt_decay hy (inverse_cut hz h₃)
    rw [←add_assoc]
    refine (sqrt_le_sqrt (he j hj)).trans ?_
    refine (sqrt_subadd (by positivity) (by unfold cutAt; positivity)).trans (add_le_add ?_ h₄)
    refine (sqrt_subadd (by positivity) (by positivity)).trans (add_le_add h₁ ?_)
    exact (sqrt_le_sqrt h₂).trans (sqrt_decay (by positivity) le_rfl)
  refine (sum_le_sum hw).trans ?_
  rw [sum_add_distrib,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (expSeries_bound S (by positivity)) (by positivity))
    (sum_from_ends (by positivity) (by positivity) (by norm_num) hn (fun _ _ ↦ le_rfl))

include H hv hb hm hz hd ha hr in
theorem Prescription.shifterr (hα : 0 ≤ α)
    (hS : ∀ j ∈ S, 1 ≤ j + α ∧ (j:ℝ) + α ≤ M ∧ relevant d A L (j+α)) :
    ∑ j ∈ S, √(prob G₀.law (missed P s L M (j+α))) ≤ shiftCost ι C σ B A :=
  sum_discrepancies hα (fun j hj ↦ ⟨(hS j hj).1,(hS j hj).2.1⟩) hz
    (tailRate_pos ι H.scale.positive hb) (mismatchCost_pos ..).le
    (issueCost_nonneg ι H.scale.roots.pos ha) _
    (fun j hj ↦ H.missed_bounds G₀ hv hb hm hz hd ha hr (hS j hj).1
      (hS j hj).2.1 (hS j hj).2.2)

end
end
end PolynomialVisits.Valuations
