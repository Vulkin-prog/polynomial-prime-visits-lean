module

public import PolynomialVisits.LatticeVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Total variation of the centered weighted law at the model times -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E P K A H₀ : ℝ} {J S : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}
  {t u : ι → ℝ≥0} {g : (ι → ℤ) → ℂ}

def variationNorm {X : Type*} (f : X → ℂ) := ∑' x, ‖f x‖

def chaosRow (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (F : Ω → ℂ) (j : ℕ) :=
  ∑' α, chaosWeight α j * ‖∫ ω, F ω * (polyAt r N j α ω : ℂ) ∂μ‖ ^ 2

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem chaosRow_nonneg (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (F : Ω → ℂ) (j : ℕ) : 0 ≤ chaosRow μ r N F j :=
  tsum_nonneg fun _ ↦ mul_nonneg (chaosWeight_nonneg _ _) (sq_nonneg _)

omit [DecidableEq ι] in
theorem constant_removed {α : ι → ℕ} (hj : 0 < j) {c : (ι → ℕ) → ℂ} (hc : c 0 = 0) :
    ‖c α‖ ^ 2 ≤ j * (chaosWeight α j * ‖c α‖ ^ 2) := by
  by_cases ha : α = 0
  · simp [ha,hc]
  have hk : 1 ≤ ∑ b, α b := by
    obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
    have h1 : α b ≠ 0 := hb
    exact (Nat.one_le_iff_ne_zero.mpr h1).trans (single_le_sum (f := α)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ b))
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  rw [← mul_assoc, chaosWeight, mul_min_of_nonneg _ _ hp.le, mul_one, mul_div_cancel₀ _ hp.ne']
  exact le_mul_of_one_le_left (sq_nonneg _) (le_min (by exact_mod_cast hj) (by exact_mod_cast hk))

omit [DecidableEq ι] in
theorem Counts.centered_variation (hn : Counts μ r N L M)
    (ht : Rates (fun i j ↦ (r i j:ℝ)) L M h) (hj : j ∈ Icc L M) (hF : MemLp F 2 μ) :
    Variation (extendCounts (centered μ N F j)) (√(j * chaosRow μ r N F j)) := by
  refine lattice_variation (t := fun i ↦ r i j) (fun i ↦ ht.pos i j hj)
    (fun x hx ↦ ite_eq_right (fun hs ↦ hx (asInt_range x hs))) ?_
  intro T
  have he : (extendCounts (centered μ N F j) ∘ asInt) = centered μ N F j := by
    ext x
    simp [extendCounts,show ∀ i, 0 ≤ asInt x i from fun _ ↦ Int.natCast_nonneg _]
  rw [he]
  let t (i : ι) := r i j
  let c := coeff μ r N F j
  have hp : 0 < j := ht.start.trans (mem_Icc.mp hj).1
  apply le_of_tendsto (errorSq_tendsto (u := synthesis t c) (fun x _ ↦ hn.centered_limit hj ht hF x))
  refine Eventually.of_forall fun s ↦ ?_
  have hb : errorSq T (poissonWeight t) (synthesis t c s) ≤ ∑ α ∈ s, ‖c α‖^2 :=
    hn.synthesis_bound hj ht id Function.injective_id s T c
  refine hb.trans ((sum_le_sum (fun α _ ↦ constant_removed (α := α) (c := c) hp coeff_zero)).trans ?_)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold c
  simp_rw [coeff_energy]
  exact (hn.summable ht hF hj).sum_le_tsum s
    (fun α _ ↦ mul_nonneg (chaosWeight_nonneg _ _) (sq_nonneg _))

omit [DecidableEq ι] in
theorem Counts.weighted_tv (hn : Counts μ r N L M)
    (ht : Rates (fun i j ↦ (r i j:ℝ)) L M h) (hJ : J ⊆ Icc L M) (hF : UnitTest μ F) :
    ∑ j ∈ J, variationNorm (deviation μ (liftN N) (fun j i ↦ r i j) F j)^2 / j ≤
      8 * (h:ℝ) * (∫ ω, ‖F ω‖^2 ∂μ) := by
  refine le_trans (b := ∑ j ∈ J, chaosRow μ r N F j) (sum_le_sum fun j hj ↦ ?_)
    ((sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ ↦ chaosRow_nonneg μ r N F j)).trans
      (hn.chaos ht hF.sq))
  have hp : (0:ℝ) < j := by exact_mod_cast ht.start.trans (mem_Icc.mp (hJ hj)).1
  have he : deviation μ (liftN N) (fun j i ↦ r i j) F j =
      extendCounts (centered μ N F j) := funext fun x ↦ (hn.centered_cell (hJ hj) hF x).symm
  rw [div_le_iff₀ hp, mul_comm, he]
  exact (le_sqrt (tsum_nonneg (fun _ ↦ norm_nonneg _))
    (mul_nonneg hp.le (chaosRow_nonneg μ r N F j))).mp
      (hn.centered_variation ht (hJ hj) hF.sq).bound

end
end
end PolynomialVisits
