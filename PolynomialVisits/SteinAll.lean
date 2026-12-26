module

public import PolynomialVisits.StartStein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 7.2 on the full selected set, with the exponent d/2 -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E P K : ℝ} {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}
  {Y : Type*} [AddCommGroup Y] {φ : (ι → ℤ) →+ Y} {W : ℕ → ℝ}
variable {u : ℕ → ι → ℝ≥0} {i : ι} {x : ι → ℤ}
  {a b : ℕ → (ι → ℤ) → ℂ}

def atomScale (d j : ℕ) := (√(j:ℝ))^d

theorem atomScale_nonneg (d j : ℕ) : 0 ≤ atomScale d j := by unfold atomScale; positivity

theorem atomScale_mono {l : ℕ} (d : ℕ) (h : j ≤ l) : atomScale d j ≤ atomScale d l :=
  pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (Nat.cast_le.mpr h)) _

def withStart (d L : ℕ) (c G : ℝ) := L * ((1+atomScale d L)*c^2) + G

variable {d : ℕ} {S : Finset ℕ} {G F₄ R : ℝ}

theorem cost_with_start {X : Type*} {f : ℕ → X → ℂ}
    (hs : S ⊆ J) (hL : J \ S ⊆ range L)
    (hu : ∀ j ∈ J \ S, Variation (f j) R)
    (hg : ∑ j ∈ S, lawCost (atomScale d j) (f j) ≤ G) :
    ∑ j ∈ J, lawCost (atomScale d j) (f j) ≤ withStart d L R G := by
  rw [← sum_sdiff hs]
  refine add_le_add ?_ hg
  have hh (j) (hj : j ∈ J \ S) : lawCost (atomScale d j) (f j) ≤ (1+atomScale d L)*R^2 := by
    refine ((hu j hj).cost (atomScale_nonneg _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (atomScale_mono d (mem_range.mp (hL hj)).le)) (sq_nonneg _)
  have he := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at he
  have hp := atomScale_nonneg d L
  exact he.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card hL).trans (card_range L).le)) (by positivity))

/-- The probability reduction of both estimates in Theorem 7.2. The
large indices have a common coupling with one shift. The initial segment
requires only bounded first moments relative to the reference parameters.
Taking `u j i = b i * j` and `S = {j ∈ J | L ≤ j}` gives the paper's choice. -/
theorem stein_all (H : Joint μ r N U Z L M h S δ B C D)
    (A : Atoms μ r Z S φ (atomScale d) P K) (V : NearRates r u S δ E)
    (I : SteinInputs μ r u Z S φ (atomScale d) K F₄)
    (hf₄ : 0 ≤ F₄) (hs : S ⊆ J) (hL : J \ S ⊆ range L)
    {m : ℕ → ι → ℝ≥0}
    (hx : ∀ j ∈ J \ S, ∀ᵐ ω ∂μ, ∀ i, 0 ≤ Z j ω i)
    (hm : ∀ j ∈ J \ S, Measurable (Z j))
    (hp : ∀ j ∈ J \ S, Matched (lawGrid μ (Z j)) (m j))
    (hr : ∀ j ∈ J \ S, ∀ i, 0 < (u j i:ℝ) ∧ (m j i:ℝ) ≤ R * (u j i:ℝ))
    (hF : UnitTest μ F) (i : ι) :
    (∀ j ∈ J, Summable (delta i (deviation μ Z u F j)) ∧
      Summable (stein i (u j i) (weightedLaw μ F (Z j)))) ∧
    ∑ j ∈ J, lawCost (atomScale d j) (pushMass φ (delta i (deviation μ Z u F j))) ≤
      withStart d L 4 (deltaPrice (Fintype.card ι) h δ B C D E P K F₄) ∧
    ∑ j ∈ J, lawCost (atomScale d j) (pushMass φ (stein i (u j i) (weightedLaw μ F (Z j)))) ≤
      withStart d L (R+1) (steinPrice (Fintype.card ι) h δ B C D E P K F₄) := by
  obtain ⟨hl,hd,hz⟩ := H.stein_theorem A V I hf₄ hF i
  have hu (j) (hj : j ∈ J \ S) := delta_variation hF (hm j hj) u i
  have hv (j) (hj : j ∈ J \ S) :
      Variation (stein i (u j i) (weightedLaw μ F (Z j))) (R+1) :=
    (stein_variation (hp j hj) (hx j hj) (hm j hj) hF (hr j hj i).1 i).mono
      (add_le_add ((div_le_iff₀ (hr j hj i).1).mpr (hr j hj i).2) le_rfl)
  refine ⟨?_,cost_with_start hs hL (fun j hj ↦ (hu j hj).push φ) hd,
    cost_with_start hs hL (fun j hj ↦ (hv j hj).push φ) hz⟩
  intro j hj
  by_cases hj' : j ∈ S
  · exact hl j hj'
  have he := Finset.mem_sdiff.mpr ⟨hj,hj'⟩
  exact ⟨(hu j he).summable,(hv j he).summable⟩

end
end
end PolynomialVisits
