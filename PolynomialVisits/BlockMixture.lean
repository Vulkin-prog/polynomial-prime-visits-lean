module

public import PolynomialVisits.CombinedTransfer
public import PolynomialVisits.BlockLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative transfer for finitely many moving targets and tests -/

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

variable [Nonempty I] {ι : Type*} [Fintype ι] {U : ℝ} {w : ι → ℕ → ℝ}

def mixedMoment (E : Finset (I → ℕ)) (Y : ℕ → (I → ℕ) → κ → ℤ) (k : ι → ℕ → κ → ℤ)
    (w : ι → ℕ → ℝ) (q T : ℕ) :=
  (∑ x ∈ E, combinedRatio (Fintype.card κ) Y k w T x ^ q) / E.card

omit [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ] [Nonempty I] [Fintype κ]
    [Fintype I] [∀ i, Fintype (J i)] in
theorem combinedRatio_eq (hL : 0 < L) (ht : (T:ℝ) ≤ M) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (k : ι → ℕ → κ → ℤ) (w : ι → ℕ → ℝ)
    (d : ℕ) (z : ∀ i, Source J L M B i) :
    combinedRatio d (projected P s L M B m φ) k w T z =
      combinedRatio d (path P s L B m φ) k w T (integers z) := by
  rw [combinedRatio,combinedRatio,Occupation.combined,Occupation.combined]
  congr 1
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun j hj ↦ ?_
  rw [point,point,projected_eq hL ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans ht)]

omit [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ] [Nonempty I] in
theorem Coupling.mixed_moment (hL : 0 < L) (ht : (T:ℝ) ≤ M) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (k : ι → ℕ → κ → ℤ) (w : ι → ℕ → ℝ) (q : ℕ) :
    (∫ z, combinedRatio (Fintype.card κ) (projected P s L M B m φ) k w T z ^ q ∂G.measure) =
      mixedMoment (cells P s v₀ N L M) (path P s L B m φ) k w q T := by
  simp_rw [combinedRatio_eq hL ht]
  exact G.uniform.mean_real
    (fun x ↦ combinedRatio (Fintype.card κ) (path P s L B m φ) k w T x ^ q)

def combinedError (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (c : Constants I) (σ B K R : ℝ) (ι : Type*) [Fintype ι] (U : ℝ) (q p : ℕ) :=
  q * (Fintype.card ι * (U * √(transport P φ c σ B K R))) +
    2 * (combinedPrice ι U (countPrice J c σ B R (q+p)) (q+p) +
      combinedPrice ι U (momentCost R 1 (q+p)) (q+p))

include D hd hl hq hk hp in
theorem Prepared.combined_near (ht : (T:ℝ) ≤ M) (hT : 0 < T)
    (m : ∀ i, J i → Bool) (k : ι → ℕ → κ → ℤ)
    (hw : ∀ a, ∀ j ∈ Icc 1 T, 0 ≤ w a j ∧ w a j ≤ U) (hu : 0 ≤ U)
    (q : ℕ) {p : ℕ} (h : 0 < p) :
    visitMass (Fintype.card κ) T ^ saving q p *
      |mixedMoment (cells P s v₀ N L M) (path P s L B m φ) k w q T -
        (∫ z, combinedRatio (Fintype.card κ) (modelAt φ (arrivals J L M B 0)) k w T z ^ q
          ∂G.measure)| ≤ combinedError P φ c σ B K R ι U q p := by
  let d := Fintype.card κ
  let Z := projected P s L M B m φ
  let Y := modelAt φ (arrivals J L M B 0)
  have hz : ∀ j ∈ Icc 1 T, Measurable (Z j) := fun _ _ ↦ Measurable.of_discrete
  have H' := (D.gaussian G hl hq ht).toKernel
  have hκ : 0 < Fintype.card κ := by omega
  have hg : grid (Icc 1 T) T M 0 := ⟨le_rfl,zero_le_one,by simpa using ht,le_rfl⟩
  have he := combined_transfer hT hz H'.meas fun a ↦
    weighted_transfer (k a) (hw a) hu (sqrt_nonneg _) ((D.level_transfer hg G hκ hk hp hq m).2 (k a))
  rw [← G.mixed_moment (zero_lt_one.trans_le D.length) ht]
  refine compare_moments (visitMass_one d hT) h q (combinedRatio_integrable hz d k w)
    (combinedRatio_integrable H'.meas d k w) ?_ ?_ he
  · exact combinedRatio_bound hz k hw hu (by omega)
      (fun a ↦ D.ratio_estimate G hl hd hq ht hT m (k a) _)
  · exact combinedRatio_bound H'.meas k hw hu (by omega)
      (fun a ↦ H'.ratio_bound hT (k a) _)

end Blocks

end
end
end PolynomialVisits
