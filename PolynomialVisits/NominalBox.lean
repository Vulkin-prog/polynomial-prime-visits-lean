module

public import PolynomialVisits.ReplaceWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Asymptotics for boxes with the limiting transform in place of the exact one -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

variable {τ w₀ d₀ C₀ : ℝ} {costs : I → ℝ} {T : Finset ℕ}
    {l : κ → (Σ i, J i) → ℤ}
variable [Nonempty I]

variable [DecidableEq κ] (hl : Lifts φ l)
variable {K : Set (κ → ℝ)} {k k' : κ → ℤ} {V₀ C E U x₀ : ℝ}
variable {d η : ℝ} {lo hi : κ → ℤ} {v : (κ → ℤ) → κ → ℝ}
    (W : WindowLaw G t m φ K E d C)
variable {r ε : ℝ} {g : (κ → ℝ) → κ → ℝ}
    (Z : SaddleControl P φ K U ε g)

def slackCost (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (B q : ℝ) :=
  pressureCost J c B 0 * (q+q^2)

def gapBill (η t : ℝ) := η + η^2 * log (2+t)

def Nominal (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (g : (κ → ℝ) → κ → ℝ)
    (lo hi : κ → ℤ) (price F x : ℝ) :=
  let w := fun k ↦ nominalWeight P t φ (g (t⁻¹ • toRealVec k)) k
  |inLevels G t m φ (latticeBox lo hi) - ∑ k ∈ latticeBox lo hi, w k| ≤
    exp (2*F) * (price + F*x) * ∑ k ∈ latticeBox lo hi, w k

section
omit [Nonempty I]

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem bill_estimate (ht : 1 ≤ t) (hq : 0 ≤ q) (hη : 0 ≤ η) (hη' : η ≤ 1) :
    q*η+(q*η)^2*driftScale t ≤ (q+q^2)*gapBill η t := by
  have hh := log_nonneg (by linarith : 1 ≤ 2+t)
  unfold driftScale gapBill
  linarith only [mul_le_mul_of_nonneg_left (by nlinarith : η^2 ≤ η) (sq_nonneg q),
    mul_nonneg (mul_nonneg hq (sq_nonneg η)) hh]

variable (ht' : t ≤ M) (hd : 0 < d) (hc : 0 ≤ C) (hbox : lo ≤ hi)
    (hu : 0 ≤ U) (h₀ : 0 ≤ η) (hη : η ≤ ε) (hs : U * η ≤ 1)
    (ha : Around P φ t η (latticeBox lo hi)) (hη' : η ≤ 1)
    (hj : columnBudget φ * U * η ≤ 1/8)

include D W Z ht' hd hc hbox hu h₀ hη hs ha hη' hj in
theorem WindowLaw.nominal (ht : poolClock J c B 0 ≤ t) (hx : η^2*log (2+t) ≤ 1) :
    Nominal G t m φ g lo hi (windowLoss φ C E d t (U*η) lo hi)
      (slackCost J c B (columnBudget φ * U)) (gapBill η t) := by
  have ht₀ := (poolClock_one ..).trans ht
  have hp := columnBudget_pos φ
  have hl := pressureCost_nonneg J c B 0
  have hf : 0 ≤ slackCost J c B (columnBudget φ * U) := by unfold slackCost; positivity
  have hb : gapBill η t ≤ 2 := by unfold gapBill; linarith
  refine W.repriced G Z (zero_lt_one.trans_le ht₀) hd hc hbox hu h₀ hη hs ha
    (le_trans (mul_le_mul_of_nonneg_left hb hf) (le_of_eq (mul_comm ..))) (fun y hy ↦ ?_)
  have hy' : columnBudget φ * ‖y‖ ≤ columnBudget φ * U * η :=
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy hp.le
  refine (D.pressure_error ht ht' (by positivity) hj hy' m).trans ?_
  rw [slackCost,mul_assoc (pressureCost J c B 0)]
  exact mul_le_mul_of_nonneg_left (bill_estimate ht₀ (by positivity) h₀ hη') hl

include D W Z ht' hd hc hbox hu h₀ hη hs ha hη' hj in
theorem WindowLaw.covered_nominal (ht : poolClock J c B A ≤ t)
    (he : Covered P s (observed L t B) A) :
    Nominal G t m φ g lo hi (windowLoss φ C E d t (U*η) lo hi)
      (2 * pressureCost J c B A * (columnBudget φ * U)) η := by
  have ht₀ := (poolClock_one ..).trans ht
  have hp := columnBudget_pos φ
  have hl := pressureCost_nonneg J c B A
  have hf : 0 ≤ 2 * pressureCost J c B A * (columnBudget φ * U) := by positivity
  refine W.repriced G Z (zero_lt_one.trans_le ht₀) hd hc hbox hu h₀ hη hs ha
    (le_trans (mul_le_mul_of_nonneg_left (by linarith : η ≤ 2) hf)
      (le_of_eq (mul_comm ..))) (fun y hy ↦ ?_)
  have hy' : columnBudget φ * ‖y‖ ≤ columnBudget φ * U * η :=
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy hp.le
  simpa only [mul_assoc] using D.covered_pressure ht ht' he (by positivity) hj hy' m

end

end Blocks

end
end
end PolynomialVisits
