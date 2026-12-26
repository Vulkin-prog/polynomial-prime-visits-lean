module

public import PolynomialVisits.SteinEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linearizing an arbitrary nearby reference law before either difference -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t u : ι → ℝ≥0}
  {R δ C D : ℝ} {a i : ι} {x w : ι → ℤ} {j : ℕ} {f g : (ι → ℤ) → ℂ}

def tangentLattice (t u : ι → ℝ≥0) (x : ι → ℤ) :=
  qC u x - qC t x - correction t (fun i ↦ (displacementRate t u i : ℂ)) x

theorem tangentLattice_eq (ht : ∀ i, 0 < (t i:ℝ)) (u : ι → ℝ≥0) (z : ι → ℕ) :
    tangentLattice t u (asInt z) = ↑(tangentError t u z) := by
  rw [tangentLattice,correction_asInt ht]
  simp [qC,tangentError]

theorem tangentLattice_sum (ht : ∀ i, 0 < (t i:ℝ)) (u : ι → ℝ≥0) :
    HasSum (fun x ↦ ‖tangentLattice t u x‖^2 / qMass t x)
      (exp (sharpCost t (displacementRate t u)) - 1 - sharpCost t (displacementRate t u)) := by
  apply (asInt_injective.hasSum_iff (fun x h ↦ ?_)).mp
  · refine (exact_chi_sq ht u).congr_fun fun z ↦ ?_
    rw [Function.comp_apply, tangentLattice_eq ht, qMass_asInt,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
  · have hh : qMass t x = 0 := ite_eq_right (fun hx ↦ h (asInt_range x hx))
    rw [hh,div_zero]

theorem exponential_second {x : ℝ} (hx : 0 ≤ x) : exp x - 1 - x ≤ exp x * x^2 := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (by linarith : 0 ≤ 1+x)
  have he := mul_le_mul_of_nonneg_left h (exp_pos x).le
  rw [← mul_assoc (exp x) (exp (-x)), ← exp_add, add_neg_cancel, exp_zero] at he
  linarith only [he]

omit [DecidableEq ι] in
theorem sharpCost_estimate (hδ : 0 < δ) (hj : 0 < (j:ℝ))
    (hd : ∀ i, |(u i:ℝ) - t i| ≤ D) (hs : ∀ i, δ * j ≤ (t i:ℝ)) :
    sharpCost t (displacementRate t u) ≤ shiftPrice (Fintype.card ι) D δ / j := by
  have h := reverse_estimate (t := u) (u := t) hδ hj
    (fun i ↦ by rw [abs_sub_comm]; exact hd i) hs
  rw [reverseCost, sharpCost] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun i _ ↦ ?_
  unfold displacementRate
  rw [sub_sq_comm]

theorem tangentLattice_bound (hδ : 0 < δ) (hj : 0 < j) (hd : ∀ i, |(u i:ℝ) - t i| ≤ D)
    (hs : ∀ i, δ * j ≤ (t i:ℝ)) (T : Finset (ι → ℤ)) :
    errorSq T (qMass t) (tangentLattice t u) ≤
      inversePrice (Fintype.card ι) D δ * (1 / (j:ℝ)^2) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have ht (i : ι) : 0 < (t i:ℝ) := lt_of_lt_of_le (by positivity) (hs i)
  have he := tangentLattice_sum ht u
  have h := he.summable.sum_le_tsum T fun _ _ ↦ div_nonneg (sq_nonneg _) (qMass_nonneg _ _)
  rw [he.tsum_eq] at h
  have hc := sharpCost_estimate hδ hj' hd hs
  have hp := hc.trans (div_le_self (show 0 ≤ shiftPrice (Fintype.card ι) D δ by
    unfold shiftPrice; positivity) (by exact_mod_cast hj : 1 ≤ (j:ℝ)))
  refine (h.trans (exponential_second (sharpCost_nonneg _ _))).trans ?_
  have hq := pow_le_pow_left₀ (sharpCost_nonneg _ _) hc 2
  refine (mul_le_mul (exp_le_exp.mpr hp) hq (sq_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [div_pow,inversePrice]
  ring

end
end
end PolynomialVisits
