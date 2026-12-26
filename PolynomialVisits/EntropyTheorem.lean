module

public import PolynomialVisits.LargeTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The probabilistic reduction of the first theorem -/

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

variable {K P W : ℝ}

def entropyBound (d h L : ℕ) (C δ B D P W K : ℝ) :=
  L * |startPrice d L P (B*L + W) K| + largePrice d h C δ B D P W K

theorem exceptional_count {R ε : ℝ} (f : ℕ → ℝ) (he : 0 < ε)
    (hh : ∑ j ∈ J, f j ^ 2 ≤ R) :
    ((J.filter (fun j ↦ ε < f j)).card:ℝ) ≤ R / ε^2 := by
  let I := {j ∈ J | ε < f j}
  rw [le_div_iff₀ (by positivity)]
  have he' : (I.card:ℝ) * ε^2 = ∑ _ ∈ I, ε^2 := by rw [sum_const, nsmul_eq_mul]
  rw [he']
  refine (sum_le_sum (s := I) (fun j hj ↦ pow_le_pow_left₀ he.le
    (mem_filter.mp hj).2.le 2)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)).trans hh

/-- All conclusions of Theorem 1.1 from the probability estimates of §§3 and 5.
The uniform bound is independent of the last index and of the choice of times.
The hypotheses about arithmetic counts are separate from this reduction. -/
theorem Counts.entropy_theorem (hn : Counts μ r N L M)
    (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h)
    (hJ : J ⊆ Icc 1 M) (hδ : 0 < δ)
    (hs : ∀ j ∈ Icc L M, ∀ b, 4 * (δ * j) ≤ (r b j : ℝ))
    (hr : 2 ≤ δ * L)
    (hb : 0 < B) (hu : ∀ j ∈ J, ∀ a, (r a j:ℝ) ≤ B * j)
    (hy : ∀ j ∈ J, ∀ a, Measurable (N a j)) (hx : ∀ j ∈ J, Measurable (Z j))
    (hc : 0 ≤ C) (hm : ShiftMoment μ U C) (hU : Measurable U)
    (he : ∑ j ∈ J, √(mismatch μ N U Z j) ≤ D)
    (hlarge : C ≤ δ * L)
    (hmean : ∀ j ∈ J, Matched (lawGrid μ (Z j)) (m j))
    (hK : ∀ j ∈ J, Fourth (lawGrid μ (Z j)) (fun i ↦ m j i) j K)
    (hP : ∀ j ∈ J, ∀ x, lawGrid μ (Z j) x * (√(j:ℝ))^Fintype.card ι ≤ P)
    (hW : ∀ j ∈ J, ∀ i, |(m j i:ℝ) - r i j| ≤ W) :
    (∀ j ∈ J, FiniteKL (lawGrid μ (Z j)) (poissonWeight (m j))) ∧
    ∑ j ∈ J, distance μ Z m j ^ 2 ≤ ∑ j ∈ J, relative μ Z m j ∧
    ∑ j ∈ J, relative μ Z m j ≤ entropyBound (Fintype.card ι) h L C δ B D P W K ∧
    ∀ ε : ℝ, 0 < ε → ((J.filter (fun j ↦ ε < distance μ Z m j)).card:ℝ) ≤
      entropyBound (Fintype.card ι) h L C δ B D P W K / ε^2 := by
  let I := {j ∈ J | L ≤ j}
  have sub : I ⊆ J := filter_subset _ _
  have sub' : I ⊆ Icc L M := fun j hj ↦ mem_Icc.mpr
    ⟨(mem_filter.mp hj).2, (mem_Icc.mp (hJ (sub hj))).2⟩
  have large (j : ℕ) (hj : j ∈ I) : δ * L ≤ δ * j :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_filter.mp hj).2) hδ.le
  have budget := (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ ↦ sqrt_nonneg _)).trans he
  obtain ⟨hf,htv,hkl⟩ := hn.entropy_moments ht sub' hδ hs (fun j hj ↦ hr.trans (large j hj))
    hb (fun j hj ↦ hu j (sub hj)) (fun j hj ↦ hy j (sub hj)) (fun j hj ↦ hx j (sub hj))
    hc hm hU budget (fun j hj ↦ hlarge.trans (large j hj))
    (fun j hj ↦ hmean j (sub hj)) (fun j hj ↦ hK j (sub hj)) (fun j hj ↦ hP j (sub hj))
    (fun j hj ↦ hW j (sub hj))
  let cost := startPrice (Fintype.card ι) L P (B*L+W) K
  have small : J \ I ⊆ range L := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    exact mem_range.mpr (lt_of_not_ge (fun h ↦ h2 (mem_filter.mpr ⟨h1,h⟩)))
  have early (j : ℕ) (hj : j ∈ J \ I) : FiniteKL (lawGrid μ (Z j)) (poissonWeight (m j)) ∧
      distance μ Z m j ^ 2 ≤ relative μ Z m j ∧ relative μ Z m j ≤ cost := by
    have hj' := (mem_sdiff.mp hj).1
    have hj1 : 1 ≤ (j:ℝ) := by exact_mod_cast (mem_Icc.mp (hJ hj')).1
    have hj2 := Nat.cast_le (α := ℝ) |>.mpr (mem_range.mp (small hj)).le
    apply bounded_time hj1 hj2 (hmean j hj') (hK j hj') (hP j hj')
    intro i
    linarith [(abs_le.mp (hW j hj' i)).2, hu j hj' i, mul_le_mul_of_nonneg_left hj2 hb.le]
  have h1 : ∑ j ∈ J, distance μ Z m j ^ 2 ≤ ∑ j ∈ J, relative μ Z m j := by
    rw [← sum_sdiff sub, ← sum_sdiff sub (f := relative μ Z m)]
    exact add_le_add (sum_le_sum fun j hj ↦ (early j hj).2.1) htv
  have h2 : ∑ j ∈ J, relative μ Z m j ≤ entropyBound (Fintype.card ι) h L C δ B D P W K := by
    rw [← sum_sdiff sub]
    refine add_le_add ?_ hkl
    have he' := sum_le_card_nsmul (J \ I) (relative μ Z m) |cost|
      (fun j hj ↦ (early j hj).2.2.trans (le_abs_self _))
    rw [nsmul_eq_mul] at he'
    exact he'.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card small).trans (card_range L).le)) (abs_nonneg _))
  refine ⟨?_, h1, h2, fun _ hε ↦ exceptional_count _ hε (h1.trans h2)⟩
  intro j hj
  by_cases h : j ∈ I
  · exact hf j h
  · exact (early j (mem_sdiff.mpr ⟨hj,h⟩)).1

end
end
end PolynomialVisits
