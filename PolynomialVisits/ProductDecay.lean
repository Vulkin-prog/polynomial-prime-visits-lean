module

public import PolynomialVisits.TwoMasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier damping of an array from lower bounds in the generating directions -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Matrix
variable {Ω ι κ β : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ} {c t R : ℝ} {y : κ → ℝ}

def slopeDecay (l : κ → ι → ℤ) (c : ℝ) :=
  c * decayRate l / ((Fintype.card ι:ℝ)+1)

omit [DecidableEq ι] [DecidableEq κ] in
theorem slopeDecay_pos (l : κ → ι → ℤ) (hc : 0 < c) : 0 < slopeDecay l c :=
  div_pos (mul_pos hc (decayRate_pos _)) (by positivity)

theorem Lifts.damping (hl : Lifts φ l) (hy : ‖y‖ ≤ π)
    (hc : 0 < c) (ht : 0 < t) {u : ℝ} (hu : 0 ≤ u) (hr : u ≤ R)
    (hi : ∀ i, u ≤ R * exp (-(c*t*(1-cos (angle φ y i))))) :
    u ≤ R * exp (-(slopeDecay l c*t*‖y‖^2)) := by
  let d := Fintype.card ι
  have hR := hu.trans hr
  have hh := prod_le_prod₀ (s := univ) (fun _ _ ↦ hu) (fun i _ ↦ hi i)
  rw [prod_const,prod_mul_distrib,prod_const,card_univ,←exp_sum,sum_neg_distrib,←mul_sum] at hh
  rw [←pow_le_pow_iff_left₀ hu (by positivity) (Nat.succ_ne_zero d),
    mul_pow,pow_succ u,pow_succ R,←exp_natCast_mul,mul_right_comm (R^d)]
  refine mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (by positivity))) hr hu (by positivity)
  have he := hl.torus hy
  rw [slopeDecay,Nat.cast_succ]
  unfold d
  have hw : 0 < (Fintype.card ι : ℝ)+1 := by positivity
  field_simp
  linarith

variable [Fintype β]

def arrayWeight (W : β → Ω → ℝ) (a : β → Ω) := ∏ p, W p (a p)

def arrayImage {κ : Type*} (Z : β → Ω → κ → ℤ) (a : β → Ω) := ∑ p, Z p (a p)

omit [DecidableEq κ] in
theorem factor_transform (U : β → Finset Ω) (W : β → Ω → ℝ) (Z : β → Ω → κ → ℤ)
    (y : κ → ℝ) :
    finiteTransform (Fintype.piFinset U) (arrayWeight W) (arrayImage Z) y =
      ∏ p, finiteTransform (U p) (W p) (Z p) y := by
  unfold finiteTransform
  rw [prod_univ_sum]
  exact sum_congr rfl fun a _ ↦ by
    rw [arrayWeight,arrayImage,Complex.ofReal_prod,latticePhase_sum,prod_mul_distrib]

end
end
end PolynomialVisits
