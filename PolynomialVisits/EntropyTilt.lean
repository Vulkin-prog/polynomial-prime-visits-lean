module

public import PolynomialVisits.RareTilts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing log partition functions by the two tangent inequalities -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Matching
open Filter Real Relative Valuations
variable {α : Type*} {μ ν X F : α → ℝ} {a b d K R t : ℝ}

def truncatedFee (d K : ℝ) :=
  1/(d*log 2/2) * exponentialCost (d*log 2) K

theorem Weight.truncated (hw : Weight μ) (hK : 0 ≤ K) (hd : 0 < d)
    (hX : ∀ z, 0 ≤ X z) (ht : 0 ≤ t)
    (he : ∀ x : ℝ, 0 ≤ x → x ≤ t → prob μ (fun z ↦ x ≤ X z) ≤ K * loss d x) :
    Moment μ (fun z ↦ min (X z) t) (truncatedFee d K) := by
  have hp := mul_pos hd (log_pos (by norm_num : (1:ℝ) < 2))
  have hz : ∀ z, 0 ≤ min (X z) t := fun z ↦ le_min (hX z) ht
  have hh : ∀ x : ℝ, 0 ≤ x → prob μ (fun z ↦ x ≤ min (X z) t) ≤ K * exp (-(d*log 2*x)) := by
    intro x hx
    by_cases h : x ≤ t
    · refine (hw.mono (fun z h' ↦ le_trans h' (min_le_left _ _))).trans
        ((he x hx h).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hK))
      have hl := log_le_log (by norm_num : (0:ℝ) < 2) (le_add_of_nonneg_right hx)
      linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hd.le hx)]
    rw [prob_zero (fun z hz ↦ (h (le_trans hz (min_le_right _ _))).elim)]
    positivity
  have hp' := half_pos hp
  refine (hw.moment_of_tail hz hp hK hh).dominate hw hz (one_div_pos.mpr hp') fun z ↦ ?_
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp']
  linarith only [add_one_le_exp (d*log 2/2 * min (X z) t)]

/-- Either density may be used. Only its first moment of the discrepancy is needed. -/
theorem Weight.log_compare (hw : Weight μ) (hv : Weight ν)
    (hμ : HasSum μ 1) (hν : Moment ν X K) (hX : Moment μ X K)
    (hR : 0 ≤ R) (he : ∀ z, ν z = μ z * exp (F z))
    (hf : ∀ z, |F z| ≤ R * X z) :
    0 < ∑' z, ν z ∧ |log (∑' z, ν z)| ≤ R * K := by
  obtain ⟨z,hz⟩ : ∃ z, μ z ≠ 0 := by
    by_contra! h
    have hh := hμ.tsum_eq
    simp [h] at hh
  let Z := ∑' z, ν z
  have hz' : 0 < Z := hv.sum.tsum_pos hv.pos z (by
    rw [he]; exact mul_pos (lt_of_le_of_ne (hw.pos z) (Ne.symm hz)) (exp_pos _))
  have h₁ : ∀ z, ν z ≤ μ z + R * (ν z * X z) := by
    intro z
    have hp := mul_le_mul_of_nonneg_left
      (show 1 - R * X z ≤ exp (-(F z)) by
        linarith only [(abs_le.mp (hf z)).2,add_one_le_exp (-(F z))]) (hv.pos z)
    rw [show ν z * exp (-(F z)) = μ z by
      rw [he,mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]] at hp
    linarith
  have h₂ : ∀ z, μ z * (1 - log Z) - R * (μ z * X z) ≤ ν z / Z := by
    intro z
    have hp := mul_le_mul_of_nonneg_left
      (show 1 - log Z - R * X z ≤ exp (F z - log Z) by
        linarith only [(abs_le.mp (hf z)).1,add_one_le_exp (F z - log Z)]) (hw.pos z)
    rw [exp_sub,exp_log hz',←mul_div_assoc,←he] at hp
    linarith
  have hu := hasSum_le h₁ hv.sum.hasSum (hμ.add (hν.1.hasSum.mul_left R))
  have hl := hasSum_le h₂ ((hμ.mul_right _).sub (hX.1.hasSum.mul_left R))
    (hv.sum.hasSum.div_const Z)
  rw [div_self hz'.ne',one_mul] at hl
  change Z ≤ _ at hu
  refine ⟨hz',abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hl,mul_le_mul_of_nonneg_left hX.2 hR]
  linarith only [hu,log_le_sub_one_of_pos hz',mul_le_mul_of_nonneg_left hν.2 hR]

end Matching

end
end
end PolynomialVisits
