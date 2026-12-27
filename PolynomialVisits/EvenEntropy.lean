module

public import PolynomialVisits.Guessing
public import PolynomialVisits.EntropyTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A lower bound on entropy from deterministic even parity -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LastBit
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Unit → ℕ → Ω → ℕ} {M j : ℕ} {r : Unit → ℝ≥0}

theorem signed_sum (t : ℝ) :
    HasSum (fun n ↦ mass t n * (-1:ℝ)^n) (exp (-2*t)) := by
  have hs : Summable (fun n ↦ mass t n * (-1:ℝ)^n) := by
    refine Summable.of_norm_bounded (Signs.mass_sum t).norm fun n ↦ ?_
    simp
  have hh := Signs.signed_poisson t 0
  simp only [Signs.phase,wave,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    mul_one,Signs.parity] at hh
  suffices he : (∑' n, mass t n * (-1:ℝ)^n) = exp (-2*t) by
    exact he ▸ hs.hasSum
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum,Complex.ofReal_exp]
  push_cast
  rw [hh]
  congr 1
  ring

theorem signed_grid (r : Unit → ℝ≥0) :
    HasSum (fun x ↦ poissonWeight r x * (-1:ℝ)^(x ())) (exp (-2*r ())) := by
  have hh := (Equiv.funUnique Unit ℕ).hasSum_iff.mpr (signed_sum (r ()))
  simpa [poissonWeight,Function.comp_def] using hh

theorem log_cell {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (n : ℕ) (he : 0 < p → Even n) :
    p*(log 2+1) - q - q*(-1:ℝ)^n ≤ p*log (p/q) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    rcases Nat.even_or_odd n with h|h
    · rw [h.neg_one_pow];linarith
    rw [h.neg_one_pow];linarith
  rw [(he h).neg_one_pow]
  have hl := log_le_sub_one_of_pos (show 0 < 2/(p/q) by positivity)
  rw [log_div (by norm_num) (by positivity),div_div_eq_mul_div] at hl
  have ht := (le_div_iff₀ h).mp (show log 2-log (p/q)+1 ≤ 2*q/p by linarith)
  linarith

theorem parity_lower {p : (Unit → ℕ) → ℝ} (hp : MassOne p) (hr : 0 < (r ():ℝ))
    (hk : FiniteKL p (poissonWeight r)) (he : ∀ x, 0 < p x → Even (x ())) :
    log 2 - exp (-2*r ()) ≤ KL p (poissonWeight r) := by
  have hq := poissonWeight_hasSum r
  have hi (x : Unit → ℕ) : 0 < poissonWeight r x := by
    simpa [poissonWeight] using mass_pos hr (x ())
  have hh := hasSum_le (fun x ↦ log_cell (hp.nonneg x) (hi x) (x ()) (he x))
    (((hp.total.mul_right (log 2+1)).sub hq).sub (signed_grid r)) hk.hasSum
  unfold KL
  linarith

end LastBit

end
end
end PolynomialVisits
