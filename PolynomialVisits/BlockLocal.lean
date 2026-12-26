module

public import PolynomialVisits.BlockGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local comparisons with complex weights on arbitrary independent polynomial samples -/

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

def transport (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (c : Constants I) (σ B K R : ℝ) :=
  transferPrice φ (stride P c) (1/8) (ceiling P + allowance P c) (moment J c σ B)
    (errors J c σ B 0) K R ((start P c σ B:ℝ)+11)

def budget (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (l : κ → (Σ i, J i) → ℤ) (c : Constants I) :=
  (gaussianPrice φ l (ceiling P) (allowance P c))^2 * errorSeries

include D hg hκ hk hp hq hl in
theorem Prepared.local_laws (m : ∀ i, J i → Bool) :
    LocalOn P s (cells P s v₀ N L M) L B α m φ S
      (2 * (transport P φ c σ B K R + budget P φ l c))
      (2 * (budget P φ l c + 2 * (transport P φ c σ B K R +
        visitPrice φ R (ceiling P) (allowance P c)))) := by
  obtain ⟨G'⟩ := D.coupling
  have ho := D.observations hg G'
  have hu := D.main_range hg G' m
  have hb := D.price (a := start P c σ B) hg hκ
  have ha := D.grid_peak hg G' hp m
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one D.length
  constructor
  · have hh := hu.unweighted_levels ho hq hκ regular_subset
      (fun _ _ ↦ Measurable.of_discrete) hk ha hb hl
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
    intro j h
    rw [G'.gap hL (hg.time h)]
  intro f hf
  have hh := hu.weighted_levels ho hq hκ regular_subset
    (fun _ _ ↦ Measurable.of_discrete) hk ha hb hl (G'.uniform.test f hf)
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro j h
  rw [G'.tested hL (hg.time h)]

include hφ hκ in
/-- Both upper bounds in Theorem 1.2. The map can mix polynomial values from
all samples. Neither the times nor the tests enter the two constants. -/
theorem local_laws (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ Q R T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
      ∀ {n : ℕ} {α : ℝ} {S : Finset ℕ}, grid S n M α →
      ∀ m : ∀ i, J i → Bool, LocalOn P s (cells P s v₀ N L M) L B α m φ S Q R := by
  obtain ⟨c,T,hc⟩ := prepare hP hH hσ hB
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  obtain ⟨K,hk,hp⟩ := peak_bound hφ H σ B c P
  obtain ⟨R,hq⟩ := poisson_bounds hφ (ceiling P) (2 * allowance P c)
  refine ⟨2 * (transport P φ c σ B K R + budget P φ l c),
    2 * (budget P φ l c + 2 * (transport P φ c σ B K R +
      visitPrice φ R (ceiling P) (allowance P c))),T,?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hu ht n α S hg m
  exact (h hu ht).local_laws hg hl hκ hk hp hq m

end
end
end PolynomialVisits.Blocks
