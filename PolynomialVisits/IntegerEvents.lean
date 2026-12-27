module

public import PolynomialVisits.UniformSaddle
public import PolynomialVisits.UniformFrequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Connecting the window law to the literal finite arithmetic sample -/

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

omit [Fintype I] [∀ i, Fintype (J i)] [Fintype κ] in
theorem plan_arithmetic (hL : 0 < L) (ht : t ≤ M)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (z : ∀ i, Source J L M B i) :
    planLevel P s L M B t m φ true (fun i ↦ (z i).1) =
      φ (vectors P s L B t m (integers z)) := by
  apply congrArg φ
  funext p
  exact congrFun (readCounts_eq (B := B) hL ht (P p.1) (s p.1) (m p.1) (integers z p.1)) p.2

omit [Fintype κ] in
theorem Coupling.integer_event (hL : 0 < L) (ht : t ≤ M)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (Q : (κ → ℤ) → Prop) :
    prob G.coupled (fun z ↦ Q (planLevel P s L M B t m φ true z)) =
      (∑ x ∈ cells P s v₀ N L M, if Q (φ (vectors P s L B t m x)) then (1:ℝ) else 0) /
        (cells P s v₀ N L M).card := by
  let X := fun z : ∀ i, Source J L M B i ↦
    decide (Q (planLevel P s L M B t m φ true (fun i ↦ (z i).1)))
  let Y := fun x ↦ decide (Q (φ (vectors P s L B t m x)))
  have he := G.uniform.frequency (Y := X) (Z := Y)
    (fun z ↦ by simp only [X,Y,plan_arithmetic hL ht]) true
  rw [←G.coupled_measure]
  simpa only [X,Y,decide_eq_true_eq] using he

end Blocks

end
end
end PolynomialVisits
