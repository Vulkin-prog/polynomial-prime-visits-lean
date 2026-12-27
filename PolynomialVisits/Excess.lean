module

public import PolynomialVisits.ModelCentral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A cubic minorant for the positive part of the normalized count -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {a D : ℝ} {d : ℕ}

def excess (a x : ℝ) := max (x-a) 0

def surplus (μ : Measure Ω) (a : ℝ) (X : Ω → ℝ) := ∫ ω, excess a (X ω) ∂μ

theorem excess_integrable (a : ℝ) (h : Integrable X μ) :
    Integrable (fun ω ↦ excess a (X ω)) μ :=
  (h.sub (integrable_const a)).pos_part

theorem surplus_le (a : ℝ) (hx : Integrable X μ) (hy : Integrable Y μ) :
    surplus μ a X ≤ surplus μ a Y + ∫ ω, |Y ω - X ω| ∂μ := by
  have he : Integrable (fun ω ↦ |Y ω - X ω|) μ := (hy.sub hx).abs
  rw [surplus,surplus,← integral_add (excess_integrable a hy) he]
  refine integral_mono (excess_integrable a hx) ((excess_integrable a hy).add he) fun ω ↦ ?_
  have h := (le_abs_self _).trans (abs_max_sub_max_le_abs (X ω - a) (Y ω - a) 0)
  rw [sub_sub_sub_cancel_right,abs_sub_comm] at h
  exact sub_le_iff_le_add'.mp h

/-- A proof by three moments avoids any appeal to weak convergence or determinacy
of the limiting law in the optimality argument. -/
theorem cubic_minorant (ha : 0 ≤ a) (hD : 0 < D) {x : ℝ} (hx : 0 ≤ x) :
    (x^2 - a*x - x^3 / D) / D ≤ excess a x := by
  rw [div_le_iff₀ hD,excess]
  rcases le_total x D with h|h
  · have hh := mul_le_mul_of_nonneg_left (le_max_left (x-a) 0) hx
    have hu := mul_le_mul_of_nonneg_left h (le_max_right (x-a) 0)
    nlinarith [div_nonneg (pow_nonneg hx 3) hD.le]
  · have hh : x^2 ≤ x^3/D := (le_div_iff₀ hD).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)])
    linarith [mul_nonneg ha hx,mul_nonneg (le_max_right (x-a) 0) hD.le]

theorem cubic_surplus (ha : 0 ≤ a) (hD : 0 < D) (hx : ∀ ω, 0 ≤ X ω)
    (hi : ∀ q : ℕ, Integrable (fun ω ↦ X ω^q) μ) :
    ((∫ ω, X ω^2 ∂μ) - a*(∫ ω, X ω ∂μ) - (∫ ω, X ω^3 ∂μ)/D)/D ≤ surplus μ a X := by
  have h : Integrable X μ := by simpa using hi 1
  have h₂ : Integrable (fun ω ↦ X ω^2 - a*X ω) μ := (hi 2).sub (h.const_mul a)
  have h₃ : Integrable (fun ω ↦ X ω^3 / D) μ := (hi 3).div_const D
  rw [← integral_const_mul,← integral_sub (hi 2) (h.const_mul a),
    ← integral_div,← integral_sub h₂ h₃,← integral_div]
  exact integral_mono ((h₂.sub h₃).div_const D) (excess_integrable a h)
    fun ω ↦ cubic_minorant ha hD (hx ω)

def truncation (d : ℕ) (a : ℝ) :=
  (|returnMoment d a 3|+1) / (returnMoment d a 2 - a^2)

def margin (d : ℕ) (a : ℝ) :=
  (returnMoment d a 2 - a*a - returnMoment d a 3 / truncation d a) / truncation d a

theorem truncation_pos (hd : d = 1 ∨ d = 2) (ha : 0 < a) : 0 < truncation d a :=
  div_pos (by positivity) (sub_pos.mpr (return_second hd ha))

theorem margin_pos (hd : d = 1 ∨ d = 2) (ha : 0 < a) : 0 < margin d a := by
  have hp := truncation_pos hd ha
  have hh := sub_pos.mpr (return_second hd ha)
  rw [margin,← sq]
  refine div_pos (sub_pos.mpr ((div_lt_iff₀ hp).mpr ?_)) hp
  rw [truncation,mul_div_cancel₀ _ hh.ne']
  linarith [le_abs_self (returnMoment d a 3)]

end Occupation

end
end
end PolynomialVisits
