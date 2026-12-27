module

public import PolynomialVisits.NominalBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Putting the relative error, the finite window and the box estimates together -/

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

def ExactBox (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (g : (κ → ℝ) → κ → ℝ)
    (lo hi : κ → ℤ) (price : ℝ) :=
  let v := fun k ↦ g (t⁻¹ • toRealVec k)
  let w := windowWeight P s L M B t m φ v
  |inLevels G t m φ (latticeBox lo hi) - ∑ k ∈ latticeBox lo hi, w k| ≤
    price * ∑ k ∈ latticeBox lo hi, w k

def boxLimit (D U ε : ℝ) :=
  min ε (min 1 (min (1 / (1+U)) (1 / (8*(1+D*U)))))

omit [Nonempty I] [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem boxLimit_pos {b : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ U) (he : 0 < ε) :
    0 < boxLimit b U ε := by unfold boxLimit; positivity

omit [Nonempty I] [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem boxLimit_le {b : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ U) (hn : 0 ≤ η)
    (hs : η ≤ boxLimit b U ε) :
    η ≤ ε ∧ η ≤ 1 ∧ U * η ≤ 1 ∧ b * U * η ≤ 1/8 := by
  unfold boxLimit at hs
  obtain ⟨he,h₀⟩ := le_min_iff.mp hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h₀
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  rw [le_div_iff₀ (by positivity)] at h₃ h₄
  exact ⟨he,h₁,by linarith,by linarith⟩

def Moderate (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (K : Set (κ → ℝ))
    (c : Constants I) (C E d A : ℝ) :=
  ∀ (g : (κ → ℝ) → κ → ℝ) (U ε : ℝ), 0 ≤ U → 0 < ε → SaddleControl P φ K U ε g →
    ∀ η, 0 ≤ η → η ≤ boxLimit (columnBudget φ) U ε →
    ∀ lo hi, lo ≤ hi → Around P φ t η (latticeBox lo hi) →
      let price := windowLoss φ C E d t (U*η) lo hi
      let F := slackCost J c B (columnBudget φ * U)
      let F' := 2 * pressureCost J c B (max A (carrierCap c)) * (columnBudget φ * U)
      AllSaddles P φ t K (latticeBox lo hi) (fun k ↦ g (t⁻¹ • toRealVec k)) ∧
      ExactBox G t m φ g lo hi price ∧
      (η^2*log (2+t) ≤ 1 → Nominal G t m φ g lo hi price F (gapBill η t)) ∧
      (L^2 ≤ cutAt (exp L) t ∨ Covered P s (observed L t B) A →
        Nominal G t m φ g lo hi price F' η)

omit [Nonempty I] [DecidableEq I] [∀ i, DecidableEq (J i)] [Fintype I] [∀ i, Fintype (J i)] in
theorem Covered.raise (hC : Covered P s T A) (ha : A ≤ F) : Covered P s T F := by
  intro i
  obtain ⟨d,hd,he⟩ := hC i
  exact ⟨d,hd,he.trans ha⟩

include D W in
omit [Nonempty I] in
theorem WindowLaw.complete (ht : poolClock J c B 0 ≤ t)
    (ha : poolClock J c B (max A (carrierCap c)) ≤ t)
    (ht' : t ≤ M) (hd : 0 < d) (hc : 0 ≤ C) :
    Moderate G t m φ K c C E d A := by
  intro g U ε hu _ Z η hn hη lo hi hl ha'
  have ht₀ := zero_lt_one.trans_le ((poolClock_one ..).trans ht)
  obtain ⟨he,h₁,h₂,h₃⟩ := boxLimit_le (columnBudget_pos φ).le hu hn hη
  refine ⟨(Z.levels ht₀ hu he ha').1,W.moderate G Z ht₀ hd hc hl hu hn he h₂ ha',
    W.nominal D G Z ht' hd hc hl hu hn he h₂ ha' h₁ h₃ ht,fun hx ↦ ?_⟩
  refine W.covered_nominal D G Z ht' hd hc hl hu hn he h₂ ha' h₁ h₃ ha ?_
  rcases hx with hz|hh
  · exact (D.covered_square hz).raise (le_max_right ..)
  · exact hh.raise (le_max_left ..)

end Blocks

end
end
end PolynomialVisits
