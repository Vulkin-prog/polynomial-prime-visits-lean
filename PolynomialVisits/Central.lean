module

public import PolynomialVisits.Walk
import Mathlib.Tactic.Positivity

/-! # The translated centered masses in a central band

A common displacement may be tested on a different finite set of cells
at each observation time. No rectangular shape is required.
-/

namespace PolynomialVisits
open MeasureTheory Finset Filter
open scoped NNReal Topology

@[expose] public section
noncomputable section

namespace Counts
variable {ι Ω κ : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ}
  {L M h : ℕ} {F : Ω → ℂ} {B : ℝ} {w : ι → ℤ}
  (hn : Counts μ r N L M) (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h)
  (hF : MemLp F 2 μ) (hB : 0 ≤ B)
include hn ht hF hB

theorem centered_walk {T : Finset κ} {x y : κ → ι → ℕ}
    {j : ℕ} (hj : j ∈ Icc L M) (hjB : ∀ b, (j : ℝ) ≤ B * (r b j : ℝ))
    (hx : Set.InjOn x ↑T)
    (h1 : ∀ u ∈ T, InBand (fun a ↦ r a j) (x u))
    (h2 : ∀ u ∈ T, InBand (fun a ↦ r a j) (y u))
    (hd : displacement T x y w) :
    errorSq T (fun u ↦ poissonWeight (fun a ↦ r a j) (x u))
      (fun u ↦ centered μ N F j (y u) - centered μ N F j (x u)) ≤
        8 ^ length₁ w * ((8 * B + 24) *
          ∑' α, chaosWeight α j * ‖∫ ω, F ω * (polyAt r N j α ω : ℂ) ∂μ‖ ^ 2) := by
  let t (a : ι) := r a j
  let c := coeff μ r N F j
  have hp : (0 : ℝ) < j := by exact_mod_cast ht.start.trans (mem_Icc.mp hj).1
  have hu := hn.centered_limit hj ht hF
  apply le_of_tendsto (errorSq_tendsto
    (u := fun s u ↦ synthesis t c s (y u) - synthesis t c s (x u))
    (fun u _ ↦ (hu (y u)).sub (hu (x u))))
  refine Eventually.of_forall fun s ↦ ?_
  have hw := finite_walk (hn.synthesis_bound hj ht) (fun b ↦ ht.pos b j hj)
    hp hB hjB (show c 0 = 0 from coeff_zero) s hx h1 h2 hd
  refine hw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (by positivity)) (by positivity))
  unfold energy c
  simp_rw [coeff_energy]
  exact (hn.summable ht hF hj).sum_le_tsum s
    (fun α _ ↦ mul_nonneg (chaosWeight_nonneg _ _) (sq_nonneg _))

/-- Uniform in the selected times, displacement and sets of cells. -/
theorem centered_band {J : Finset ℕ} (hJ : J ⊆ Icc L M)
    (hjB : ∀ j ∈ J, ∀ b, (j : ℝ) ≤ B * (r b j : ℝ))
    (T : ℕ → Finset κ) (x y : κ → ι → ℕ)
    (hx : ∀ j ∈ J, Set.InjOn x ↑(T j))
    (h1 : ∀ j ∈ J, ∀ u ∈ T j, InBand (fun a ↦ r a j) (x u))
    (h2 : ∀ j ∈ J, ∀ u ∈ T j, InBand (fun a ↦ r a j) (y u))
    (hd : ∀ j ∈ J, displacement (T j) x y w) :
    ∑ j ∈ J, errorSq (T j) (fun u ↦ poissonWeight (fun a ↦ r a j) (x u))
      (fun u ↦ centered μ N F j (y u) - centered μ N F j (x u)) ≤
        8 ^ length₁ w * ((8 * B + 24) * (8 * h * (∫ ω, ‖F ω‖ ^ 2 ∂μ))) := by
  refine le_trans (sum_le_sum fun j hj ↦ hn.centered_walk ht hF hB (hJ hj)
    (hjB j hj) (hx j hj) (h1 j hj) (h2 j hj) (hd j hj)) ?_
  rw [← mul_sum, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (hn.chaos ht hF)
  exact sum_le_sum_of_subset_of_nonneg hJ fun j _ _ ↦
    tsum_nonneg fun α ↦ mul_nonneg (chaosWeight_nonneg α j) (sq_nonneg _)

end Counts
end
end
end PolynomialVisits
