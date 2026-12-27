module

public import PolynomialVisits.BlockTargets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharpness of both weighted local bounds for the integer samples -/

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

include D hl hq in
theorem Prepared.gaussian (ht : (T:ℝ) ≤ M) :
    GaussianWalk G.measure T (modelAt φ (arrivals J L M B 0)) (realImage φ (slopes P))
      (diffusion φ (slopes P)) R (gaussianPrice φ l (ceiling P) (2 * allowance P c)) := by
  have hg : grid (Icc 1 T) T M 0 := ⟨le_rfl,zero_le_one,by simpa using ht,le_rfl⟩
  exact gaussian_walk (D.observations hg G) hq hl (D.walk G φ T)

include D hk hp hq in
omit [DecidableEq κ] in
theorem Prepared.count_close (hκ : 0 < Fintype.card κ) (ht : (T:ℝ) ≤ M)
    (m : ∀ i, J i → Bool) (k : ℕ → κ → ℤ) :
    (∫ z, |countAt (projected P s L M B m φ) k 1 T z -
      countAt (modelAt φ (arrivals J L M B 0)) k 1 T z| ∂G.measure) ≤
      √(visitMass (Fintype.card κ) T) * √(transport P φ c σ B K R) := by
  have hg : grid (Icc 1 T) T M 0 := ⟨le_rfl,zero_le_one,by simpa using ht,le_rfl⟩
  exact count_transfer ((D.level_transfer hg G hκ hk hp hq m).2 k (fun _ ↦ 1))

include hφ hd in
/-- The optimality assertion in Theorem 1.2. The same test of the integers
works at every time. It does not depend on the diverging multiplier or on U. -/
theorem optimality (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    {v' : ℕ → ℝ} (hv : ∀ j, 0 < j → 0 < v' j) (hv' : Tendsto v' atTop atTop)
    (U : ℝ) :
    ∃ T₀ : ℕ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M →
      ∀ {T : ℕ}, T₀ ≤ T → (T:ℝ) ≤ M → ∀ m : ∀ i, J i → Bool,
      U < ∑ j ∈ Icc 1 T, v' j * visitWeight (Fintype.card κ) j *
        ‖gapTest P s (cells P s v₀ N L M) L B 0 m φ
          (centralTest P s L B m φ T) j (centralPath P φ j)‖^2 := by
  obtain ⟨c,M₀,hc⟩ := prepare hP hH hσ hB
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  obtain ⟨K,hk,hp⟩ := peak_bound hφ H σ B c P
  obtain ⟨R,hq⟩ := poisson_bounds hφ (ceiling P) (2 * allowance P c)
  have hκ : 0 < Fintype.card κ := by omega
  have hV : (diffusion φ (slopes P)).PosDef :=
    diffusion_pos hφ fun p ↦ (hP p.1).positive p.2
  have hh := sharp_test.{max u v} hd hV (realImage φ (slopes P)) R
    (gaussianPrice φ l (ceiling P) (2 * allowance P c)) 0
    (√(transport P φ c σ B K R)) hv hv' U
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (hh.and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M₀)))
  refine ⟨T₀,?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hu T ht ht' m
  have D' := h hu ((hT₀ T ht).2.trans ht')
  obtain ⟨G'⟩ := D'.coupling
  have he := (hT₀ T ht).1 (D'.gaussian G' hl hq ht') (isCentral P φ T)
    (Z := projected P s L M B m φ) (fun _ _ ↦ Measurable.of_discrete)
    (D'.count_close G' hk hp hq hκ ht' m (centralPath P φ))
  refine he.trans_eq (sum_congr rfl fun j hj ↦ ?_)
  rw [G'.central_score (zero_lt_one.trans_le D'.length) ht' hj]

end Blocks

end
end
end PolynomialVisits
