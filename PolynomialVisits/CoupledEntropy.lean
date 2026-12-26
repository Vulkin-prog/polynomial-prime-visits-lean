module

public import PolynomialVisits.ShiftEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Entropy summability from the coupled process -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E : ℝ} {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ} {m : ℕ → ι → ℝ≥0}

def center (r : ι → ℕ → ℝ≥0) (μ : Measure Ω) (U : Ω → ι → ℤ) (j : ℕ) :=
  correctedRate (fun a ↦ r a j) (avgShift μ U)

def estimate (d h : ℕ) (C δ B D E : ℝ) :=
  budgetKL d C δ (centralConstant d h δ C) (tailConstant d C δ B D) E

def relative (μ : Measure Ω) (Z : ℕ → Ω → ι → ℤ) (m : ℕ → ι → ℝ≥0) (j : ℕ) :=
  KL (lawGrid μ (Z j)) (poissonWeight (m j))

def distance (μ : Measure Ω) (Z : ℕ → Ω → ι → ℤ) (m : ℕ → ι → ℝ≥0) (j : ℕ) :=
  TV (lawGrid μ (Z j)) (poissonWeight (m j))

omit [Fintype ι] [DecidableEq ι] in
theorem corrected_bounds {t : ι → ℝ≥0} {w : ι → ℝ} {R : ℝ}
    (ht : ∀ i, 4 * R ≤ (t i:ℝ)) (hw : ∀ i, |w i| ≤ C) (hR : C ≤ R) :
    displacementRate t (correctedRate t w) = w ∧
    (∀ i, |(correctedRate t w i:ℝ) - t i| ≤ C) ∧
    (∀ i, (t i:ℝ) ≤ 2 * correctedRate t w i) ∧
    (∀ i, R ≤ (correctedRate t w i:ℝ)) := by
  have hc (i : ι) : |w i| ≤ (t i:ℝ) := by linarith [ht i, hw i, abs_nonneg (w i)]
  refine ⟨displacement_corrected hc, ?_, ?_, ?_⟩
  · intro i
    rw [correctedRate_eq hc, add_sub_cancel_left]
    exact hw i
  · intro i
    rw [correctedRate_eq hc]
    linarith [ht i, (abs_le.mp (hw i)).1, abs_nonneg (w i), hw i]
  · intro i
    rw [correctedRate_eq hc]
    linarith [ht i, (abs_le.mp (hw i)).1, abs_nonneg (w i), hw i]

/-- Analytic step of Theorem 1.1 on any finite set of large times. -/
theorem Counts.entropy (hn : Counts μ r N L M)
    (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h)
    (hJ : J ⊆ Icc L M) (hδ : 0 < δ)
    (hs : ∀ j ∈ Icc L M, ∀ b, 4 * (δ * j) ≤ (r b j : ℝ))
    (hr : ∀ j ∈ J, 2 ≤ δ * j)
    (hb : 0 < B) (hu : ∀ j ∈ J, ∀ a, (r a j:ℝ) ≤ B * j)
    (hy : ∀ j ∈ J, ∀ a, Measurable (N a j)) (hx : ∀ j ∈ J, Measurable (Z j))
    (hc : 0 ≤ C) (hm : ShiftMoment μ U C) (hU : Measurable U)
    (he : ∑ j ∈ J, √(mismatch μ N U Z j) ≤ D)
    (hlarge : ∀ j ∈ J, C ≤ δ * j)
    (hmean : ∀ j ∈ J, Matched (lawGrid μ (Z j)) (m j))
    (hlog : ∀ j ∈ J, LogMoment (lawGrid μ (Z j)) (poissonWeight (center r μ U j)) E) :
    (∀ j ∈ J, FiniteKL (lawGrid μ (Z j)) (poissonWeight (m j))) ∧
    ∑ j ∈ J, distance μ Z m j ^ 2 ≤ ∑ j ∈ J, relative μ Z m j ∧
    ∑ j ∈ J, relative μ Z m j ≤ estimate (Fintype.card ι) h C δ B D E := by
  obtain ⟨f,g,hfg,hf,ha,hg,hb'⟩ :=
    hn.decomposition ht hJ hδ hs hr hb hu hy hx hc hm hU (one_test μ) he
  let a j := boxCost r δ j (f j)
  let b j := ∑' x, ‖g j x‖
  have h1 (j : ℕ) (hj : j ∈ J) : FiniteKL (lawGrid μ (Z j)) (poissonWeight (m j)) ∧
      distance μ Z m j ^ 2 ≤ relative μ Z m j ∧ relative μ Z m j ≤
        mixedPrice (Fintype.card ι) C δ (a j) (b j) E j := by
    have hj' := hJ hj
    have hj0 : 0 < j := lt_of_lt_of_le Nat.zero_lt_one
      (ht.start.trans (mem_Icc.mp hj').1)
    obtain ⟨heq,hd,hc',hu'⟩ := corrected_bounds (t := fun i ↦ r i j)
      (hs j hj') (hm.avg_bound hU) (hlarge j hj)
    refine entropy_transfer (fun i ↦ ht.pos i j hj') hδ hj0 hd hc' hu' heq
      (by positivity) (hs j hj') (hf j) (hg j hj) (hx j hj) (hmean j hj) (hlog j hj) ?_
    intro x
    rw [hn.poisson_law hj']
    exact hfg j x
  exact ⟨fun j hj ↦ (h1 j hj).1, sum_le_sum fun j hj ↦ (h1 j hj).2.1,
    (sum_le_sum fun j hj ↦ (h1 j hj).2.2).trans (mixed_total _ _ _ _ ha
      (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hb')⟩

end
end
end PolynomialVisits
