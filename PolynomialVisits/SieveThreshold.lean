module

public import PolynomialVisits.SieveTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Thresholds for the interval sieve, uniform up to L / log L -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {N n r d : ℕ} {S T : Finset ℕ} {H C L c u σ : ℝ} {x : ℕ → ℝ}
  {B R : Fin n → Finset ℕ}

def sieveThreshold (C c : ℝ) :=
  max (max 1 (10/c)) (max (exp (1+20*C/c)) (18*C/(500*c)))

theorem regime_of_range (hC : 0 ≤ C) (hc : 0 < c) (hL : 2 ≤ L)
    (hl : 1 ≤ log L) (hu : sieveThreshold C c ≤ u) (hb : u ≤ L / log L) :
    Regime C c L u := by
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hu
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hb'
  have hu' : 0 < u := by linarith
  have he : 1 + 20*C/c ≤ log (2+u) :=
    (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have he' : 0 ≤ 20*C/c := by positivity
  have hp := zero_lt_one.trans_le hl
  have hb₁ := (le_div_iff₀ hp).mp hb
  refine ⟨hC,hc,by linarith,h₁,?_,by linarith,?_,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hc).mp h₂
  · rw [mul_comm c]
    exact (div_le_iff₀ hc).mp (by linarith only [he])
  · rw [mul_comm _ u]
    exact (div_le_iff₀ (by positivity)).mp h₄
  · have hs : 2+u ≤ L^2 := by nlinarith
    have ht := log_le_log (by linarith) hs
    rw [log_pow] at ht
    norm_num at ht
    linarith [mul_le_mul_of_nonneg_left ht hu'.le]

theorem size_condition (hσ : 0 < σ) (hL : 0 < L)
    (hD : (((range N \ S).card:ℝ) + 1) ≤ exp (σ*L/20))
    (hS : exp (9*σ*L/10) ≤ (S.card:ℝ))
    (hd : (d:ℝ) ≤ exp (σ*L/3)) :
    (((range N \ S).card:ℝ) + 1) * d ≤ exp (-(1005*(σ/2000)*L)) * S.card := by
  refine (mul_le_mul hD hd (by positivity) (exp_pos _).le).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hS (exp_pos _).le))
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [mul_pos hσ hL]

end
end
end PolynomialVisits.Relative
