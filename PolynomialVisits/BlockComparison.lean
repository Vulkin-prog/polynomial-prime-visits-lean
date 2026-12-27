module

public import PolynomialVisits.MomentComparison
public import PolynomialVisits.BlockOccupation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison at rate J to any power strictly above minus one half -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations Occupation
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ]
    {l : κ → (Σ i, J i) → ℤ} {T : ℕ} {K R : ℝ}
    (hφ : Function.Surjective φ) (hl : Lifts φ l)
    (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hk : 0 ≤ K) (hp : PeakBound P H σ B c φ K)
    (hq : PoissonBounds φ (ceiling P) (2 * allowance P c) R)

variable [Nonempty I]

def momentError (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (c : Constants I) (σ B K R : ℝ) (q p : ℕ) :=
  q * √(transport P φ c σ B K R) +
    2 * (countPrice J c σ B R (q+p) + momentCost R 1 (q+p))

include D hd hl hq hk hp in
theorem Prepared.moment_near (ht : (T:ℝ) ≤ M) (hT : 0 < T)
    (m : ∀ i, J i → Bool) (k : ℕ → κ → ℤ) (q : ℕ) {p : ℕ} (h : 0 < p) :
    visitMass (Fintype.card κ) T ^ saving q p *
      |sampleMoment (cells P s v₀ N L M) (path P s L B m φ) k q T -
        (∫ z, Occupation.ratio (Fintype.card κ) (modelAt φ (arrivals J L M B 0)) k T z ^ q
          ∂G.measure)| ≤ momentError P φ c σ B K R q p := by
  let d := Fintype.card κ
  let Z := projected P s L M B m φ
  let Y := modelAt φ (arrivals J L M B 0)
  have hz : ∀ j ∈ Icc 1 T, Measurable (Z j) := fun _ _ ↦ Measurable.of_discrete
  have hw := (D.gaussian G hl hq ht).toKernel
  have hκ : 0 < Fintype.card κ := by omega
  have he := ratio_transfer hT (D.count_close G hk hp hq hκ ht m k)
  rw [← G.sample_moment (zero_lt_one.trans_le D.length) ht]
  refine compare_moments (visitMass_one d hT) h q (ratio_integrable hz d k)
    (ratio_integrable hw.meas d k) ?_ ?_ he
  · simp only [abs_of_nonneg (ratio_nonneg ..)]
    exact D.ratio_estimate G hl hd hq ht hT m k _
  · simp only [abs_of_nonneg (ratio_nonneg ..)]
    exact hw.ratio_bound hT k _

include hφ hd in
/-- Uniform in the level sequence. The model and the sample are in one coupling
for all T, shifts of the target, multiplicity conventions and moment orders. -/
theorem moment_comparison (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ (Q : ℕ → ℕ → ℝ) (M₀ : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → M₀ ≤ M →
      ∃ G : Coupling P s v₀ N L M B, ∀ {T : ℕ}, 0 < T → (T:ℝ) ≤ M →
      ∀ (m : ∀ i, J i → Bool) (k : ℕ → κ → ℤ) (q p : ℕ), 0 < p →
      visitMass (Fintype.card κ) T ^ saving q p *
        |sampleMoment (cells P s v₀ N L M) (path P s L B m φ) k q T -
          (∫ z, Occupation.ratio (Fintype.card κ) (modelAt φ (arrivals J L M B 0)) k T z ^ q
            ∂G.measure)| ≤ Q q p := by
  obtain ⟨c,M₀,hc⟩ := prepare hP hH hσ hB
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  obtain ⟨K,hk,hp⟩ := peak_bound hφ H σ B c P
  obtain ⟨R,hq⟩ := poisson_bounds hφ (ceiling P) (2 * allowance P c)
  refine ⟨momentError P φ c σ B K R,M₀,?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hu ht
  have D' := h hu ht
  obtain ⟨G'⟩ := D'.coupling
  refine ⟨G',?_⟩
  intro T hT ht' m k q p hp'
  exact D'.moment_near G' hl hd hk hp hq ht' hT m k q hp'

end Blocks

end
end
end PolynomialVisits
