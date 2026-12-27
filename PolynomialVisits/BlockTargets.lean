module

public import PolynomialVisits.BlockWalk
public import PolynomialVisits.BlockTransfer
public import PolynomialVisits.ExcessTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact lattice levels and tests on the sampled integers -/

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

def centralPath (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (j : ℕ) := j • φ (joinBlocks (fun i a ↦ (factorCount (P i a):ℤ)))

def path (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L B : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (j : ℕ) (x : I → ℕ) := φ (vectors P s L B j m x)

omit [DecidableEq κ] [Fintype κ] in
theorem centralPath_real (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (j : ℕ) : toRealVec (centralPath P φ j) = (j:ℝ) • realImage φ (slopes P) := by
  let x := joinBlocks (fun i a ↦ (factorCount (P i a):ℤ))
  have hs : slopes P = toRealVec x := by
    funext p
    simp [slopes,x,joinBlocks,toRealVec,multiplicity]
  rw [hs,realImage_int]
  funext p
  simp [centralPath,x,toRealVec]

omit [DecidableEq κ] in
theorem isCentral (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (T : ℕ) :
    Central (realImage φ (slopes P)) 0 (centralPath P φ) T := by
  intro j _
  simp [centralPath_real]

theorem centralProfile (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (j : ℕ) : normalProfile φ (slopes P) j (centralPath P φ j) =
      Occupation.center (diffusion φ (slopes P)) := by
  simp [normalProfile,modelOffset,centralPath_real,Occupation.center]

def centralTest (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L B : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (T : ℕ) :=
  aboveMean (Fintype.card κ) (path P s L B m φ) (centralPath P φ) T
    (Occupation.center (diffusion φ (slopes P)))

theorem centralTest_le (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L B : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (T : ℕ) (x : I → ℕ) :
    ‖centralTest P s L B m φ T x‖ ≤ 1 := aboveMean_le ..

def projected (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (j : ℕ) :=
  φ ∘ actuals P s L M B 0 m j

omit [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ] [Fintype κ]
    [Fintype I] [∀ i, Fintype (J i)] in
theorem projected_eq (hL : 0 < L) (ht : (j:ℝ) ≤ M) (z : ∀ i, Source J L M B i) :
    projected P s L M B m φ j z = path P s L B m φ j (integers z) := by
  simp only [projected,Function.comp_apply,actuals_eq (α := 0) hL (by simpa using ht),
    add_zero,path]

theorem Coupling.central_score (hL : 0 < L) (ht : (T:ℝ) ≤ M) (hj : j ∈ Icc 1 T)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) :
    gapTest P s (cells P s v₀ N L M) L B 0 m φ (centralTest P s L B m φ T) j
        (centralPath P φ j) =
      testedAt G.measure (projected P s L M B m φ) (centralPath P φ)
        (Fintype.card κ) (Occupation.center (diffusion φ (slopes P)))
        (aboveMean (Fintype.card κ) (projected P s L M B m φ) (centralPath P φ) T
          (Occupation.center (diffusion φ (slopes P)))) j := by
  have hh (i : ℕ) (hi : i ∈ Icc 1 T) : (i:ℝ) ≤ M :=
    (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans ht
  have he : centralTest P s L B m φ T ∘ (integers (J := J) (L := L) (M := M) (B := B)) =
      aboveMean (Fintype.card κ) (projected P s L M B m φ) (centralPath P φ) T
        (Occupation.center (diffusion φ (slopes P))) := by
    funext z
    have hc : countAt (projected P s L M B m φ) (centralPath P φ) 1 T z =
        countAt (path P s L B m φ) (centralPath P φ) 1 T (integers z) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [point,point,projected_eq hL (hh i hi)]
    simp only [centralTest,Function.comp_apply,aboveMean,ratio,hc]
    congr 1
  rw [G.tested hL (by simpa using hh j hj),he,localWeighted,testedAt,centralProfile]
  rfl

end Blocks

end
end
end PolynomialVisits
