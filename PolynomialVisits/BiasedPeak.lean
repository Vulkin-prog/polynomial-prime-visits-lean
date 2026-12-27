module

public import PolynomialVisits.TiltMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Point probabilities with both the exponential tilt and a Rankin power -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {u₀ σ c : ℝ} {d N K p₀ : ℕ}
variable {A H₀ D₀ F J G : ℝ}
  (H : RootLimit P C) (h : Regime C c L u₀)
  (hf : RateError P B F) (hd : Carrier P s d)
  (ha : 0 ≤ A) (hr : log d ≤ A*L) (hl : 1 ≤ log L)
  (ht : 32 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t) (hu : u₀ ≤ 2*t^2)
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {U : T → (ι → ℕ) → ℝ} {D : T → ℝ} {η₀ : ℝ}

variable (h₀ : onset ι C A B F ≤ t) (hT : band L t u₀ ⊆ T)
  (hU : Comparison P s T U D η₀) (hφ : Lifts φ l)
  {a₀ : κ → ℤ}


variable {w₀ : T → ℝ} (hp : ∀ p ∈ T, p.Prime)
  (hw : ∀ p, 1 ≤ w₀ p)
  (hI : Inside L t m θ R δ) (hw₁ : ∀ p : T,
    exp (logRatio L t m θ p) * w₀ p / p.val ≤ ratioCap δ)
  (hj : C ≤ J) (hJ : tiltCost C R (ratioCap δ) ≤ 4*J)

include H h hf hd ha hr hl hz hu h₀ hT hU hφ in
theorem Comparison.on_weight {μ : (T → ι → ℕ) → ℝ} (hμ : Weight μ) (m : ι → Bool) (k : κ → ℤ)
    (Q : (T → ι → ℕ) → Prop) {b R₀ : ℝ} (hb : 0 < b)
    (hw : ∀ a, Q a → μ a * b ≤ arrayWeight U a)
    (he : (∏ p, D p) ≤ R₀ * b) :
    √t ^ Fintype.card κ * prob μ
        (fun a ↦ level φ L t m a = k ∧ Q a) ≤
      R₀ * smoothing κ (slopeDecay l (1/(4*η₀))) := by
  let G := fun a ↦ level φ L t m a = k ∧ Q a
  have hh := ((hμ).event G).mul_right b
  let g := √t ^ Fintype.card κ
  have hg : 0 ≤ g := by unfold g; positivity
  apply le_of_mul_le_mul_right _ hb
  rw [mul_assoc,←(hh.mul_left g).tsum_eq]
  apply (hh.mul_left g).summable.tsum_le_of_sum_le
  intro V
  rw [←mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hg)
    ((Comparison.peak H h hf hd ha hr hl hz hu h₀ hT hU hφ m V k).trans ?_)
  · unfold finiteAtom
    apply sum_le_sum
    intro a _
    have hn : 0 ≤ arrayWeight U a := prod_nonneg fun p _ ↦ hU.pos p _
    change Matching.part _ G a * b ≤ _
    by_cases h' : G a
    · rw [Matching.part,ite_eq_left h',ite_eq_left h'.1]
      exact hw a h'.2
    rw [Matching.part,ite_eq_right h',zero_mul]
    split <;> first | exact hn | exact le_rfl
  · rw [mul_right_comm R₀]
    exact mul_le_mul_of_nonneg_right he (smoothing_nonneg ..)

omit [Fintype ι] [DecidableEq ι] in
theorem RootLimit.enlarge (H : RootLimit P C) (hCJ : C ≤ J) : RootLimit P J :=
  ⟨H.pos.trans hCJ,fun s _ _ hp hk ↦ (H.bound s hp hk).trans
    (div_le_div_of_nonneg_right hCJ (by positivity))⟩

def concentration (l : κ → ι → ℤ) (J C R δ : ℝ) :=
  smoothing κ (slopeDecay l (1/(4*tiltSlack J C R (ratioCap δ))))

omit [DecidableEq ι] [DecidableEq κ] in
theorem concentration_nonneg (l : κ → ι → ℤ) (J C R δ : ℝ) :
    0 ≤ concentration l J C R δ := smoothing_nonneg ..

include H hf hd ha hr hl hz hu hT hφ hI hj hJ hp hw hw₁ in
theorem biased_power_peak (h' : Regime J c L u₀) (h₁ : onset ι J A B F ≤ t) (k : κ → ℤ)
    (Q : (T → ι → ℕ) → Prop) {b R₀ : ℝ} (hb : 0 < b)
    (hw' : ∀ a, Q a → biasedLaw P s L t m θ T a * b ≤
      arrayWeight (biasedPower P s (primeBias L t m θ) w₀) a)
    (he : (∏ p, powerCost J w₀ p) ≤ R₀ * b) :
    √t ^ Fintype.card κ * prob (biasedLaw P s L t m θ T)
        (fun a ↦ level φ L t m a = k ∧ Q a) ≤
      R₀ * concentration l J C R δ := by
  have hc := H.biased_comparison s hp
    (fun p _ ↦ primeBias_bounds m hI.size L t p) hw hw₁ (ratioCap_lt hI.slack) hJ
  exact Comparison.on_weight (H.enlarge hj) h' hf hd ha hr hl hz hu h₁ hT hc hφ
    ((hI.admitted hp).weight H s) m k Q hb hw' he

end Valuations

end
end
end PolynomialVisits
