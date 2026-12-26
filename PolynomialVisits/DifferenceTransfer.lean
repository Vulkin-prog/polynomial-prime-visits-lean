module

public import PolynomialVisits.CentralTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the central and outer contributions without any exponential actual tail -/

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
variable {v : ℕ → ι → ℤ} {l : ℕ → (ι → ℤ) → ℂ} {F₄ G : ℝ}
variable (H : Joint μ r N U Z L M h J δ B C D) (A : Atoms μ r Z J φ W P K)
  (V : NearRates r u J δ E)
variable (I : SteinInputs μ r u Z J φ W K F₄)

def tailPart (r : ι → ℕ → ℝ≥0) (δ : ℝ) (v : ℕ → ι → ℤ) (l f : ℕ → (ι → ℤ) → ℂ)
    (j : ℕ) := outerPart (fun i ↦ r i j) δ j (difference (v j) (l j) (f j))

def tailBudget (d : ℕ) (δ B E P K F₄ : ℝ) :=
  4 * outerPrice (P+K) (momentPrice d B E F₄) δ B * squareSeries

def differencePrice (d : ℕ) (δ B C D E P K F₄ G : ℝ) :=
  2 * (centralPrice d δ B C D P K G + tailBudget d δ B E P K F₄)

include H A V I in
theorem Joint.tail_cost (hf₄ : 0 ≤ F₄) (hF : UnitTest μ F)
    (hl : ∀ j ∈ J, Controlled (fun i ↦ r i j) j δ B (l j))
    (hv : ∀ j ∈ J, length₁ (v j) ≤ 1) :
    (∀ j ∈ J, Summable (tailPart r δ v l (deviation μ Z u F) j)) ∧
    ∑ j ∈ J, lawCost (W j) (pushMass φ (tailPart r δ v l (deviation μ Z u F) j)) ≤
      tailBudget (Fintype.card ι) δ B E P K F₄ := by
  have hh (j) (hj : j ∈ J) := projected_outer (hl j hj) (hv j hj) (V.large j hj)
    H.radius H.pos (A.pw j hj) (add_nonneg A.pa A.pq)
    (envelope_total (I.prob j hj) (I.positive j hj) (u j))
    (envelope_peak (I.prob j hj) (I.positive j hj) (H.measZ j hj) (A.actual j hj) (I.ref j hj))
    (H.moment_bound V I hj) (deviation_bound hF (H.measZ j hj) u)
  refine ⟨fun j hj ↦ (hh j hj).1, (sum_le_sum (s := J) (fun j hj ↦ (hh j hj).2)).trans ?_⟩
  rw [← mul_sum]
  have hp := A.pa
  have hk := A.pq
  have he := V.nonneg
  have hb := H.pos
  exact mul_le_mul_of_nonneg_left (squareSeries_bound J)
    (by unfold outerPrice momentPrice fourthPrice fourthPoissonPrice; positivity)

include H A V I in
theorem Joint.difference_cost (hf₄ : 0 ≤ F₄) (hF : UnitTest μ F)
    (hl : ∀ j ∈ J, Controlled (fun i ↦ r i j) j δ B (l j))
    (hv : ∀ j ∈ J, length₁ (v j) ≤ 1)
    (hg : ∀ a : ℕ → (ι → ℤ) → ℂ,
      ∑ j ∈ J, boxCost r δ j (a j) ≤ centralConstant (Fintype.card ι) h δ C →
      ∑ j ∈ J, innerError r δ j
        (difference (v j) (l j) (adjusted μ r N U u F a j)) ≤ G) :
    (∀ j ∈ J, Summable (difference (v j) (l j) (deviation μ Z u F j))) ∧
    ∑ j ∈ J, lawCost (W j) (pushMass φ (difference (v j) (l j) (deviation μ Z u F j))) ≤
      differencePrice (Fintype.card ι) δ B C D E P K F₄ G := by
  obtain ⟨a,b,he,_,ha,hb,hd⟩ := H.model.decomposition H.rates H.times H.radius H.small
    H.large H.pos H.upper H.measN H.measZ H.nonneg H.moment H.measU hF H.matched
  have hchange (j) (hj : j ∈ J) := H.change (a := a) (b := b) hF hj (he j) u
  have h₁ := H.clipped_cost A V I hF hl hv hchange (hg a ha) hb hd
  obtain ⟨ht,h₂⟩ := H.tail_cost A V I hf₄ hF hl hv
  have heq (j) : difference (v j) (l j) (deviation μ Z u F j) =
      fun x ↦ clipped r δ v l (deviation μ Z u F) j x +
        tailPart r δ v l (deviation μ Z u F) j x := by
    funext x
    by_cases hx : x ∈ centralBox (fun i ↦ r i j) δ j <;>
      simp [clipped,tailPart,centralPart,outerPart,hx]
  have hc (j) (hj : j ∈ J) := (H.clipped_peak A V I hF hj (hl j hj) (hv j hj)).1
  constructor
  · intro j hj
    rw [heq]
    exact (hc j hj).add (ht j hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [heq]
  exact projected_add φ (A.pw j hj) (hc j hj) (ht j hj)

end
end
end PolynomialVisits
