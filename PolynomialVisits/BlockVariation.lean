module

public import PolynomialVisits.BlockEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted total variation on a product of integer samples -/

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

variable [Nonempty I] [DecidableEq I] [∀ i, DecidableEq (J i)]

def variationCost (P : ∀ i, J i → ℤ[X]) (c : Constants I) (σ B : ℝ) :=
  variationPrice (Fintype.card (Σ i, J i)) (stride P c) (1/8) (ceiling P + allowance P c)
    (moment J c σ B) (errors J c σ B 0) (allowance P c) ((start P c σ B:ℝ)+11)

include D hg in
theorem Prepared.weightedtv (m : ∀ i, J i → Bool) (f : (I → ℕ) → ℂ)
    (hf : ∀ x ∈ cells P s v₀ N L M, ‖f x‖ ≤ 1) :
    ∑ j ∈ S, variationNorm
      (discrepancyAt P s (cells P s v₀ N L M) L B α m f j)^2 / (j:ℝ) ≤
      variationCost P c σ B := by
  obtain ⟨G'⟩ := D.coupling
  have ho := D.observations hg G'
  have hu := D.main_range hg G' m
  have he : ∑ j ∈ S \ regular S (start P c σ B) L α, 1/(j:ℝ) ≤
      (start P c σ B:ℝ) + 11 := by
    simpa [inverseScale,atomScale,sq_sqrt] using D.price (a := start P c σ B) hg
      (by norm_num : 0 < 2)
  have hw := hu.weighted_tv (m := targets P) (G'.uniform.test f hf) regular_subset
    (fun _ _ ↦ Measurable.of_discrete) he
    (E := allowance P c) (fun j h i ↦ by
      rw [targets_real]
      exact (ho.linear j (regular_subset h)).close i)
  refine le_trans (sum_le_sum fun j h ↦ ?_) hw
  rw [D.deviation hg G' m f h]

omit [∀ i, DecidableEq (J i)] in
/-- Equation (weightedtv), with an arbitrary bounded complex weight on the
full tuple and no need to discard short end intervals from the time set. -/
theorem weightedtv [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ Q T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
      ∀ {n : ℕ} {α : ℝ} {S : Finset ℕ}, grid S n M α →
      ∀ (m : ∀ i, J i → Bool) (f : (I → ℕ) → ℂ), (∀ x ∈ cells P s v₀ N L M, ‖f x‖ ≤ 1) →
        ∑ j ∈ S, variationNorm
          (discrepancyAt P s (cells P s v₀ N L M) L B α m f j)^2 / (j:ℝ) ≤ Q := by
  obtain ⟨c,T,hc⟩ := prepare hP hH hσ hB
  refine ⟨variationCost P c σ B,T,?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hs ht n α S hg m f hf
  exact (h hs ht).weightedtv hg m f hf

end
end
end PolynomialVisits.Blocks
