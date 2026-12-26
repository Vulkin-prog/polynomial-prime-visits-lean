module

public import PolynomialVisits.BlockLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint comparison at moving levels for independent samples -/

namespace PolynomialVisits.Blocks
open Finset Filter Real Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
  (hg : grid S n M α) (he : admissible P s S A L α)
variable (G : Coupling P s v₀ N L M B)
variable [DecidableEq I] [∀ i, LinearOrder (J i)]
variable [DecidableEq κ] {l : κ → (Σ i, J i) → ℤ}
    (hφ : Function.Surjective φ) (hl : Lifts φ l)
    (hκ : 0 < Fintype.card κ)
    (ht : 1 ≤ t) (ht' : t ≤ M)
variable [Nonempty I] {K R : ℝ} (hk : 0 ≤ K) (hp : PeakBound P H σ B c φ K)
    (hq : PoissonBounds φ (ceiling P) (2 * allowance P c) R)

def residualCost (J : I → Type*) [∀ i, Fintype (J i)] (P : ∀ i, J i → ℤ[X]) (c : Constants I)
    (σ B K R : ℝ) :=
  weightedBound (Fintype.card (Σ i, J i)) (stride P c) (1/8) (ceiling P + allowance P c)
    (moment J c σ B) (errors J c σ B 0) K R

include D hg hκ hk hp hq in
omit [DecidableEq κ] in
theorem Prepared.level_transfer (m : ∀ i, J i → Bool) :
    let Z := actuals P s L M B α m
    let N' := arrivals J L M B α
    let K' := transport P φ c σ B K R
    (∀ g, UnitTest G.measure g →
      (∑ j ∈ regular S (start P c σ B) L α, lawCost (atomScale (Fintype.card κ) j)
        (pushMass φ (shiftResidual G.measure (rates P L B α) N' Z
          g (offsets P s L M B m) j)) ≤ residualCost J P c σ B K R) ∧
      ∑ j ∈ S, atomScale (Fintype.card κ) j *
        (⨆ k, ‖coupledGap G.measure Z N' g φ j k‖^2) ≤ K') ∧
    ∀ (a : ℕ → κ → ℤ) (w : ℕ → ℂ),
      (∫ z, ‖∑ j ∈ S, w j * visitDiff Z N' φ a j z‖ ∂G.measure) ≤
        √(∑ j ∈ S, ‖w j‖^2 / atomScale (Fintype.card κ) j) * √K' := by
  have ho := D.observations hg G
  have hu := D.main_range hg G m
  have he := D.price (a := start P c σ B) hg hκ
  have ha := D.grid_peak hg G hp m
  have hw : Atoms G.measure (rates P L B α) (actuals P s L M B α m)
      (regular S (start P c σ B) L α) φ (atomScale (Fintype.card κ)) K R :=
    hq.atoms (fun _ h ↦ ho.range (regular_subset h)) hk
      (fun j h ↦ ha j (regular_subset h))
  constructor
  · intro g h'
    refine ⟨hu.weighted_projection hw h',sum_sup_bound
      (fun _ h ↦ scale_pos_time (ho.positive_time h)) (fun a ↦ ?_)⟩
    exact hu.transfer hw hκ hq (fun _ h ↦ ho.range (regular_subset h)) h' regular_subset
      (fun _ h ↦ ho.positive_time h) (fun _ _ ↦ Measurable.of_discrete) ho.meas
      (fun j h ↦ ha j (mem_sdiff.mp h).1) (fun _ h k ↦ ho.peak hq (mem_sdiff.mp h).1 k) he a
  exact hu.visit_transfer hw hκ hq (fun _ h ↦ ho.range (regular_subset h)) regular_subset
    (fun _ h ↦ ho.positive_time h) (fun _ _ ↦ Measurable.of_discrete) ho.meas
    (fun j h ↦ ha j (mem_sdiff.mp h).1) (fun _ h k ↦ ho.peak hq (mem_sdiff.mp h).1 k) he

end
end
end PolynomialVisits.Blocks
