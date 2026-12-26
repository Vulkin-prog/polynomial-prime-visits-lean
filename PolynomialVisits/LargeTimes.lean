module

public import PolynomialVisits.Fourth
public import PolynomialVisits.CoupledEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The entropy estimate for coupled counts with fourth moment and atom bounds -/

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

def largePrice (d h : ℕ) (C δ B D P W K : ℝ) :=
  estimate d h C δ B D (logPrice d δ (B+δ) P (fourthPrice d (W+C) K))

theorem Counts.entropy_moments (hn : Counts μ r N L M)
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
    (hK : ∀ j ∈ J, Fourth (lawGrid μ (Z j)) (fun i ↦ m j i) j K)
    (hP : ∀ j ∈ J, ∀ x, lawGrid μ (Z j) x * (√(j:ℝ))^Fintype.card ι ≤ P)
    (hW : ∀ j ∈ J, ∀ i, |(m j i:ℝ) - r i j| ≤ W) :
    (∀ j ∈ J, FiniteKL (lawGrid μ (Z j)) (poissonWeight (m j))) ∧
    ∑ j ∈ J, distance μ Z m j ^ 2 ≤ ∑ j ∈ J, relative μ Z m j ∧
    ∑ j ∈ J, relative μ Z m j ≤ largePrice (Fintype.card ι) h C δ B D P W K := by
  refine hn.entropy ht hJ hδ hs hr hb hu hy hx hc hm hU he hlarge hmean ?_
  intro j hj
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast ht.start.trans (mem_Icc.mp (hJ hj)).1
  obtain ⟨_,hd,_,hl⟩ := corrected_bounds (t := fun i ↦ r i j)
    (hs j (hJ hj)) (hm.avg_bound hU) (hlarge j hj)
  change ∀ i, |(center r μ U j i:ℝ) - r i j| ≤ C at hd
  have hu' (i : ι) : (center r μ U j i:ℝ) ≤ (B+δ)*j := by
    linarith [(abs_le.mp (hd i)).2, hu j hj i, hlarge j hj]
  have hw (i : ι) : |(m j i:ℝ) - center r μ U j i| ≤ W+C := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hd i)).1,(abs_le.mp (hd i)).2,
      (abs_le.mp (hW j hj i)).1,(abs_le.mp (hW j hj i)).2]
  have h := (hmean j hj).toMassOne
  exact log_moment hj' hδ (by positivity) hl hu' h (hP j hj) ((hK j hj).shift h hj' hw)

/-- A finite collection of bounded times needs no coupling.
All coordinates of the comparison law have mean one. -/
def startPrice (d : ℕ) (Y P W K : ℝ) :=
  1 + logPrice d (1/Y) 1 P (fourthPrice d (W+1) K)

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem bounded_time {Y : ℝ} (hj : 1 ≤ (j:ℝ)) (hy : (j:ℝ) ≤ Y)
    (hmean : Matched (lawGrid μ (Z j)) (m j))
    (hK : Fourth (lawGrid μ (Z j)) (fun i ↦ m j i) j K)
    (hP : ∀ x, lawGrid μ (Z j) x * (√(j:ℝ))^Fintype.card ι ≤ P)
    (hW : ∀ i, (m j i:ℝ) ≤ W) :
    FiniteKL (lawGrid μ (Z j)) (poissonWeight (m j)) ∧
    distance μ Z m j ^ 2 ≤ relative μ Z m j ∧
    relative μ Z m j ≤ startPrice (Fintype.card ι) Y P W K := by
  have hy' : 0 < Y := by linarith
  let t : ι → ℝ≥0 := fun _ ↦ 1
  have h0 (i : ι) : (t i:ℝ) = 1 := rfl
  have ht (i : ι) : 0 < (t i:ℝ) := by rw [h0 i]; norm_num
  have hh (i : ι) : 1/Y*j ≤ (t i:ℝ) := by
    rw [h0 i, one_div, inv_mul_eq_div, div_le_one hy']
    exact hy
  have hu (i : ι) : (t i:ℝ) ≤ 1 * j := by simpa [h0] using hj
  have hd (i : ι) : |(m j i:ℝ) - (t i:ℝ)| ≤ W+1 := by
    rw [h0 i,abs_le]
    constructor <;> linarith [(m j i).coe_nonneg,hW i]
  have hc := hmean.toMassOne
  have h := log_moment hj (by positivity) (by norm_num) hh hu hc hP (hK.shift hc hj hd)
  have he := unweighted_kl hc ht h
  exact ⟨(hmean.project ht he.1).summable,hmean.tv ht he.1,(hmean.minimal ht he.1).trans he.2⟩

end
end
end PolynomialVisits
