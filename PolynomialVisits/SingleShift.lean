module

public import PolynomialVisits.CountingChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One lattice displacement for all times and its law -/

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

theorem radius_le_length (a : ι → ℤ) : radius a ≤ length₁ a := by
  rw [radius,length₁,Nat.cast_sum]
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have ha (i : ι) : (((a i).natAbs:ℝ))^2 = (a i:ℝ)^2 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,sq_abs]
  exact (sum_congr rfl fun i _ ↦ (ha i).symm).le.trans
    (sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ by positivity)

theorem shift_size (m : ι → Bool) (z : Space ι W) :
    (length₁ (shift P s L M m z):ℝ) ≤ min (M^2) (discrepancy P s z.1) := by
  rw [shift]
  split
  · rename_i h
    exact (gap_le ..).trans (le_min h le_rfl)
  · rw [show length₁ (0 : ι → ℤ) = 0 by simp [length₁],Nat.cast_zero]
    exact le_min (sq_nonneg _) (by unfold discrepancy distance; positivity)

include H hv hb hm hz in
theorem Prescription.shiftlaw (m : ι → Bool) (a : ι → ℤ) :
    prob G₀.law (fun z ↦ shift P s L M m z = a) ≤
      tailFactor ι C σ B * loss (tailRate ι σ B) (radius a) := by
  have h₀ : 0 ≤ tailFactor ι C σ B := le_trans (by norm_num) (tailFactor_ge ..)
  by_cases ha : radius a ≤ M^2
  · refine le_trans ?_ (H.dtail R₀ hv hb hm hz (radius_nonneg _) ha)
    rw [←G₀.first_event]
    refine G₀.weight.mono fun z h ↦ ?_
    rw [←h]
    exact (radius_le_length _).trans ((shift_size ..).trans (min_le_right ..))
  · have hh : ∀ z, shift P s L M m (z : Space ι (observed L M B)) ≠ a := by
      intro z e
      apply ha
      rw [←e]
      exact (radius_le_length _).trans ((shift_size ..).trans (min_le_left ..))
    simp only [prob,Matching.part,ite_eq_right (hh _),tsum_zero]
    exact mul_nonneg h₀ (exp_pos _).le

end
end
end PolynomialVisits.Valuations
