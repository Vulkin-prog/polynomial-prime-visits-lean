module

public import PolynomialVisits.BlockMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The summed entropy theorem for tuples of independent integers -/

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
variable [DecidableEq I] [∀ i, DecidableEq (J i)]

variable {K : ℝ} (hp : PeakBound P H σ B c (identityMap J) K)

def entropyCost (P : ∀ i, J i → ℤ[X]) (c : Constants I) (σ B A K : ℝ) :=
  entropyBound (Fintype.card (Σ i, J i)) (stride P c) (start P c σ B) (moment J c σ B)
    (1/8) (ceiling P + allowance P c) (errors J c σ B A)
    K (center J c σ B) (fourthCost P c σ B)

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem moment_le (P : ∀ i, J i → ℤ[X]) (c : Constants I) (σ B : ℝ) :
    moment J c σ B ≤ 1/8 * (start P c σ B:ℝ) := by
  have hh : 8 * moment J c σ B ≤ (start P c σ B:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans (le_max_right ..)))
  linarith

include D hg he hp in
theorem Prepared.entropy (m : ∀ i, J i → Bool) :
    EntropyOn (rawLaw P s v₀ N L M B α m)
      (fun j ↦ poissonWeight (means P s v₀ N L M B α m j))
      S (entropyCost P c σ B A K) := by
  obtain ⟨G'⟩ := D.coupling
  have ho := D.observations hg G'
  have hu := D.main_range hg G' m
  have hs : (64:ℝ) ≤ start P c σ B := by exact_mod_cast long_start P c σ B
  refine EntropyOn.congr (p := fun j ↦ lawGrid G'.measure (actuals P s L M B α m j))
    ?_ (fun _ h ↦ D.law hg G' m h)
  refine hu.model.entropy_theorem hu.rates hg.2.2.2 hu.radius hu.small (by linarith)
    hu.pos (fun j h i ↦ (ho.linear j h).upper i) ho.meas
    (fun _ _ ↦ Measurable.of_discrete) hu.nonneg hu.moment hu.measU
    (D.mismatch hg he G' m) (moment_le P c σ B) ?_ ?_ (D.raw_peak hg G' hp m)
    (fun _ hj ↦ D.means_close hg m hj)
  · intro j hj
    rw [D.law hg G' m hj]
    exact D.matched m j
  intro j hj
  rw [D.law hg G' m hj]
  exact D.fourth hg m hj

omit [∀ i, DecidableEq (J i)] in
/-- Theorem 1.1. All constants are uniform on the admissible part of a translated
grid. The reference law has precisely the true means of the individual counts. -/
theorem entropy [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (A : ℝ) :
    ∃ Q T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
      ∀ {n : ℕ} {α : ℝ} {S : Finset ℕ}, grid S n M α → admissible P s S A L α →
      ∀ m : ∀ i, J i → Bool, EntropyOn (rawLaw P s v₀ N L M B α m)
        (fun j ↦ poissonWeight (means P s v₀ N L M B α m j)) S Q := by
  obtain ⟨c,T,hc⟩ := prepare hP hH hσ hB
  have hi : Function.Surjective (identityMap J) := fun x ↦ ⟨x,rfl⟩
  obtain ⟨K,_,hk⟩ := peak_bound hi H σ B c P
  refine ⟨entropyCost P c σ B A K,T,?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hu ht n α S hg he m
  exact (h hu ht).entropy hg he hk m

end
end
end PolynomialVisits.Blocks
