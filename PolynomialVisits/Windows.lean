module

public import PolynomialVisits.WindowEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 4.1 on short windows and moderate deviations -/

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

structure WindowEstimates (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (K : Set (κ → ℝ))
    (c : Constants I) (C E d A : ℝ) : Prop where
  levels : ∀ k y, y ∈ K → Saddle P φ t k y →
    let w := saddleWeight P s L M B t m φ y k
    √t * |onLevel G t m φ false k - w| ≤ C * w ∧
    onLevel G t m φ true k ≤ C * w ∧
    w ≤ 2 * prob G.coupled (fun z ↦ planLevel P s L M B t m φ true z - k ∈
      shiftBox κ (columnBudget φ*(8*C/d)))
  window : ∀ S v, AllSaddles P φ t K S v →
    let w := windowWeight P s L M B t m φ v
    |inLevels G t m φ S - ∑ k ∈ S, w k| ≤
      C / √t * (∑ k ∈ S, w k) + edgePrice κ (columnBudget φ) E d C * ∑ k ∈ edge S, w k
  boxes : Moderate G t m φ K c C E d A
  translations : WindowLaw G t m φ K E d C
  integer_sample : ∀ Q : (κ → ℤ) → Prop,
    prob G.coupled (fun z ↦ Q (planLevel P s L M B t m φ true z)) =
      (∑ x ∈ cells P s v₀ N L M, if Q (φ (vectors P s L B t m x)) then (1:ℝ) else 0) /
        (cells P s v₀ N L M).card

/-- Theorem 4.1. All four estimates use the same compact set and the same coupling.
The improved nominal formula also holds when the exceptional reciprocal sums are bounded by A. -/
theorem windows [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H)
    (hσ : 0 < σ) (hB : 1 ≤ B) (hφ : Function.Surjective φ) (hK : IsCompact K)
    (hp₀ : p₀.Prime) (hreg : ∀ y ∈ K, lambdaPlus (joinBlocks m) (angle φ y) < log p₀)
    (A : ℝ) :
    (∀ y, (curvature P φ y).PosDef) ∧ Function.Injective (velocity P φ) ∧
    (K ∈ 𝓝 0 → ∃ (g : (κ → ℝ) → κ → ℝ) (U ε : ℝ),
      0 ≤ U ∧ 0 < ε ∧ SaddleControl P φ K U ε g) ∧
    ∃ (c : Constants I) (T T₀ C E d : ℝ), 32 ≤ T ∧ 0 ≤ C ∧ 0 ≤ E ∧ 0 < d ∧
      ∀ᶠ L : ℝ in atTop, ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T₀ ≤ M →
        Nonempty (Coupling P s v₀ N L M B) ∧
        ∀ G : Coupling P s v₀ N L M B, HasSum G.coupled 1 ∧
          ∀ t, T ≤ t → t ≤ M → InRange p₀ L t → WindowEstimates G t m φ K c C E d A := by
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  have hb : ∀ i, 1 ≤ slopes P i := fun i ↦ (hP i.1).positive i.2
  obtain ⟨c,T₀,hc⟩ := prepare hP hH hσ hB
  obtain ⟨T,E,C,hT,hE,hC,hU⟩ := uniform_saddle P c H σ B hφ hK hp₀ hreg
  have hd := jointRate_pos J hσ hB
  let T' := max T (max (poolClock J c B 0) (poolClock J c B (max A (carrierCap c))))
  refine ⟨curvature_pos hl hb,velocity_injective hl hb,fun h ↦ velocity_inverse hl hb h,
    c,T',T₀,C,E,jointRate J σ B,hT.trans (le_max_left ..),hC,hE,hd,?_⟩
  filter_upwards [hc] with L hL
  intro s v₀ N M hs hm
  have D := hL hs hm
  refine ⟨D.coupling,fun G ↦ ⟨G.coupled_mass,fun t ht ht' hp ↦ ?_⟩⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  obtain ⟨he,hf⟩ := max_le_iff.mp hb
  obtain ⟨h₁,h₂,W⟩ := hU D G t ha ht' hp
  exact ⟨fun _ _ ↦ W.individual G h₁ h₂,fun _ _ ↦ W.boundary G (by linarith),
    W.complete D G he hf ht' hd hC,W,
    G.integer_event (zero_lt_one.trans_le D.length) ht' m φ⟩

end Blocks

end
end
end PolynomialVisits
