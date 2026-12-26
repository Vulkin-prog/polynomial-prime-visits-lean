module

public import PolynomialVisits.BlockDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stein and unweighted error bounds on actual tuples -/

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
    (hφ : Function.Surjective φ) {K U R : ℝ} (hk : 0 ≤ K) (hp : PeakBound P H σ B c φ K)
    (hu : PeakBound P H σ B c (identityMap J) U)
    (hq : PoissonBounds φ (ceiling P) (window P c σ B) R)

include hφ in
/-- Theorem 7.2 on independent blocks. The complex weight may depend on the
entire tuple and the target coordinates may mix all the blocks. -/
theorem stein_law (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (A : ℝ) :
    ∃ Q R T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
      ∀ {n : ℕ} {α : ℝ} {S : Finset ℕ}, grid S n M α → admissible P s S A L α →
      ∀ m : ∀ i, J i → Bool, SteinOn P s (cells P s v₀ N L M) L B α m φ S Q R := by
  obtain ⟨c,T,hc⟩ := prepare hP hH hσ hB
  obtain ⟨K,hk,hp⟩ := peak_bound hφ H σ B c P
  obtain ⟨R,hq⟩ := poisson_bounds hφ (ceiling P) (allowance P c)
  refine ⟨differenceCost P κ c σ B A K R,steinCost P κ c σ B A K R,T,?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hs ht n α S hg he m
  exact (h hs ht).stein_law hg he hk hp hq m

def gapMean (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (v₀ : ∀ i, ℕ → J i → ℕ) (N : I → ℕ) (L M B α : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) : ℂ :=
  ((proportion P s (cells P s v₀ N L M) L B (j+α) m φ k -
    pushMass φ (qMass (means P s v₀ N L M B α m j)) k : ℝ):ℂ)

def ErrorOn (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (v₀ : ∀ i, ℕ → J i → ℕ) (N : I → ℕ) (L M B α : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (S : Finset ℕ) (Q : ℝ) :=
  (∀ j ∈ S, Summable (gapMean P s v₀ N L M B α m φ j)) ∧
  ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (gapMean P s v₀ N L M B α m φ j) ≤ Q

include D hg he hp hk hu hq in
theorem Prepared.unwl2 (m : ∀ i, J i → Bool) :
    ErrorOn P s v₀ N L M B α m φ S ((2+K+R) * 2 * entropyCost P c σ B A U) := by
  obtain ⟨G'⟩ := D.coupling
  let Z := actuals P s L M B α m
  let u := means P s v₀ N L M B α m
  have hh := D.entropy hg he hu m
  have hw (j : ℕ) (h : j ∈ S) : lawGrid G'.measure (Z j) = rawLaw P s v₀ N L M B α m j :=
    D.law hg G' m h
  have hd := hq.unweighted (μ := G'.measure) (Z := Z) (m := u)
    (fun _ _ ↦ Measurable.of_discrete)
    (fun j _ ↦ Eventually.of_forall (pos_all P s L M B α m j))
    (D.law_matched hg G' m) (D.empirical hg m)
    hk (D.grid_peak hg G' hp m)
    (fun j h ↦ by rw [hw j h]; exact hh.1 j h)
    ((sum_congr rfl (fun j h ↦ congrArg (fun p ↦ KL p (poissonWeight (u j)))
      (hw j h))).trans_le hh.2.2.1)
  have he' (j : ℕ) (h : j ∈ S) :
      unweightedGap G'.measure Z u φ j = gapMean P s v₀ N L M B α m φ j := by
    funext k
    unfold unweightedGap gapMean
    rw [←G'.proportion (zero_lt_one.trans_le D.length) (hg.time h) m]
  refine ⟨fun j h ↦ (he' j h) ▸ hd.1 j h,le_trans (le_of_eq (sum_congr rfl ?_)) hd.2⟩
  intro j h
  rw [he' j h]

include hφ in
/-- Equation (unwl2), together with the squared variation norms. -/
theorem unwl2 (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (A : ℝ) :
    ∃ Q T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
      ∀ {n : ℕ} {α : ℝ} {S : Finset ℕ}, grid S n M α → admissible P s S A L α →
      ∀ m : ∀ i, J i → Bool, ErrorOn P s v₀ N L M B α m φ S Q := by
  obtain ⟨c,T,hc⟩ := prepare hP hH hσ hB
  obtain ⟨K,hk,hp⟩ := peak_bound hφ H σ B c P
  have hi : Function.Surjective (identityMap J) := fun x ↦ ⟨x,rfl⟩
  obtain ⟨U,_,hu⟩ := peak_bound hi H σ B c P
  obtain ⟨R,hq⟩ := poisson_bounds hφ (ceiling P) (window P c σ B)
  refine ⟨(2+K+R) * 2 * entropyCost P c σ B A U,T,?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hs ht n α S hg he m
  exact (h hs ht).unwl2 hg he hk hp hu hq m

end
end
end PolynomialVisits.Blocks
