module

public import PolynomialVisits.DifferenceTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 7.2 for a common coupling, including parameter perturbations -/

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

theorem stein_zero {t : ι → ℝ≥0} (ht : 0 < (t i:ℝ)) (x : ι → ℤ) :
    stein i (t i) (qC t) x = 0 := by
  by_cases hx : ∀ a, 0 ≤ (x + stepAt i) a
  · have h := neighbor_ratio ht hx
    rw [add_sub_cancel_right] at h
    have he : (((x i : ℝ) + 1) / t i) * qMass t (x + stepAt i) = qMass t x := by
      rw [mul_comm]
      simpa only [stepAt,Pi.add_apply, Pi.single_eq_same,Int.cast_add,Int.cast_one] using h.symm
    rw [stein,qC,qC,← Complex.ofReal_mul,he,sub_self]
  · have hx' : ¬ (∀ a, 0 ≤ x a) := by
      intro h
      apply hx
      intro a
      refine add_nonneg (h a) ?_
      by_cases he : a = i <;> simp [stepAt, he]
    have h₀ : qMass t x = 0 := ite_eq_right hx'
    have h₁ : qMass t (x + stepAt i) = 0 := ite_eq_right hx
    rw [stein,qC,qC,h₀,h₁,Complex.ofReal_zero,mul_zero,sub_zero]

omit [IsProbabilityMeasure μ] in
theorem stein_deviation (μ : Measure Ω) (Z : ℕ → Ω → ι → ℤ)
    (F : Ω → ℂ) (ht : 0 < (u j i:ℝ)) :
    stein i (u j i) (deviation μ Z u F j) =
      stein i (u j i) (weightedLaw μ F (Z j)) := by
  funext x
  have he := stein_zero (i := i) (t := u j) ht x
  unfold stein at *
  unfold deviation
  have hz := congrArg (fun z : ℂ ↦ (∫ ω, F ω ∂μ) * z) he
  rw [mul_zero] at hz
  calc
    _ = (((x i:ℝ)+1) / u j i : ℝ) * weightedLaw μ F (Z j) (x + stepAt i) -
        weightedLaw μ F (Z j) x - (∫ ω, F ω ∂μ) * ((((x i:ℝ)+1) / u j i : ℝ) * qC (u j) (x + stepAt i) -
        qC (u j) x) := by ring
    _ = _ := by rw [hz,sub_zero]

def steinPrice (d h : ℕ) (δ B C D E P K F₄ : ℝ) :=
  differencePrice d δ B C D E P K F₄ (steinBudget d h δ B C E)

def deltaPrice (d h : ℕ) (δ B C D E P K F₄ : ℝ) :=
  differencePrice d δ B C D E P K F₄ (deltaBudget d h δ C E)

include H A V I in
/-- Both alternatives in (stein). The rate `u j i` may be any perturbation
by a bounded amount satisfying the lower bound. Only fourth moments are
required for the actual tails. No maximum estimate for an exceptional
submeasure is assumed. The bounds are independent of the last index. -/
theorem Joint.stein_theorem (hf₄ : 0 ≤ F₄) (hF : UnitTest μ F) (i : ι) :
    (∀ j ∈ J, Summable (delta i (deviation μ Z u F j)) ∧
      Summable (stein i (u j i) (weightedLaw μ F (Z j)))) ∧
    ∑ j ∈ J, lawCost (W j) (pushMass φ (delta i (deviation μ Z u F j))) ≤
      deltaPrice (Fintype.card ι) h δ B C D E P K F₄ ∧
    ∑ j ∈ J, lawCost (W j) (pushMass φ (stein i (u j i) (weightedLaw μ F (Z j)))) ≤
      steinPrice (Fintype.card ι) h δ B C D E P K F₄ := by
  have hj' (j) (hj : j ∈ J) : 0 < (j:ℝ) := by exact_mod_cast H.time hj
  have hd := H.difference_cost (l := fun _ _ ↦ 1) (v := fun _ ↦ stepAt i)
    (G := deltaBudget (Fintype.card ι) h δ C E) A V I hf₄ hF
    (fun j hj ↦ controlled_one _ H.radius H.pos (hj' j hj))
    (fun _ _ ↦ (step_length i).le) (by
      intro a ha
      refine le_trans ?_ (H.delta_budget V hF ha i)
      refine sum_le_sum fun j hj ↦ ?_
      rw [delta_difference]
      exact qError_mono (box_mono (by linarith [V.large j hj] : δ*j/2/2 ≤ δ*j/2)))
  have hs := H.difference_cost (l := fun j ↦ coordinate i (u j i)) (v := fun _ ↦ -stepAt i)
    (G := steinBudget (Fintype.card ι) h δ B C E) A V I hf₄ hF
    (fun j hj ↦ controlled_coordinate H.radius H.pos (hj' j hj) (H.upper j hj i) (V.lower j hj i))
    (fun _ _ ↦ by simp [length₁_neg]) (by
      intro a ha
      simpa only [stein_difference] using H.stein_budget V hF ha i)
  have he (j) (hj : j ∈ J) : stein i (u j i) (weightedLaw μ F (Z j)) =
      difference (-stepAt i) (coordinate i (u j i)) (deviation μ Z u F j) := by
    rw [← stein_deviation (u := u) μ Z F (V.ref_pos hj i),stein_difference]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [delta_difference, he j hj]
    exact ⟨hd.1 j hj,hs.1 j hj⟩
  · simp only [delta_difference]
    exact hd.2
  · refine (sum_congr rfl ?_).le.trans hs.2
    exact fun j hj ↦ by rw [he j hj]

end
end
end PolynomialVisits
