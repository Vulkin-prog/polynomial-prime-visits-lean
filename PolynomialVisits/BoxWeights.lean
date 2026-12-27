module

public import PolynomialVisits.FaceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moderate windows by a change of weight between neighboring atoms -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

variable {τ w₀ d₀ C₀ : ℝ} {costs : I → ℝ} {T : Finset ℕ}
    {l : κ → (Σ i, J i) → ℤ}
variable [Nonempty I]

variable [DecidableEq κ] (hl : Lifts φ l)
variable {K : Set (κ → ℝ)} {k k' : κ → ℤ} {V₀ C E U x₀ : ℝ}
variable {d η : ℝ} {lo hi : κ → ℤ} {v : (κ → ℤ) → κ → ℝ}
    (W : WindowLaw G t m φ K E d C)

section
omit [Nonempty I]

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem weight_change {x p u q a τ : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (ht : 0 < τ)
    (hc : 0 ≤ C) (hη : η ≤ 1) (ha : |a| ≤ η)
    (hp : τ*|p-x| ≤ C*x) (hq : τ*|q-u| ≤ C*u) (hr : τ*|p-exp a*q| ≤ C*x) :
    x-u ≤ (3*(η+C/τ))*(x+u) := by
  have hn := (abs_nonneg _).trans ha
  have h₁ := (abs_le.mp (show |p-x| ≤ C/τ*x by
    rw [div_mul_eq_mul_div,le_div_iff₀' ht]; exact hp)).1
  have h₂ := (abs_le.mp (show |q-u| ≤ C/τ*u by
    rw [div_mul_eq_mul_div,le_div_iff₀' ht]; exact hq)).2
  have h₃ := (abs_le.mp (show |p-exp a*q| ≤ C/τ*x by
    rw [div_mul_eq_mul_div,le_div_iff₀' ht]; exact hr)).2
  have he : exp a - 1 ≤ 2*η :=
    (abs_le.mp (abs_exp_sub_one_le (ha.trans hη))).2.trans
      (mul_le_mul_of_nonneg_left ha (by norm_num))
  have he₁ := mul_le_mul_of_nonneg_right he hu
  have he₂ := mul_le_mul_of_nonneg_left h₂ (exp_pos a).le
  have he₃ := mul_le_mul_of_nonneg_right (by linarith : exp a ≤ 3) (by positivity : 0 ≤ C/τ*u)
  linarith [mul_nonneg hn hx,mul_nonneg hn hu,show 0 ≤ C/τ*x by positivity]

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem unit_radius (h : adjacent k k') : tiltRadius (toRealVec k' - toRealVec k) = 1 := by
  obtain ⟨i,hi⟩ := h
  rw [tiltRadius,sum_eq_single i]
  · rcases hi with rfl|rfl <;> simp [toRealVec,stepAt]
  · intro j _ hj
    rcases hi with rfl|rfl <;> simp [toRealVec,stepAt,Pi.single_eq_of_ne hj]
  simp

include W in
theorem WindowLaw.edge_weight {A : Finset (κ → ℤ)} (ha : AllSaddles P φ t K A v)
    (hk : k ∈ A) (hk' : k' ∈ A) (hs : adjacent k k') (hη : η ≤ 1) (hv : ‖v k‖ ≤ η) :
    let w := windowWeight P s L M B t m φ v
    w k - w k' ≤ 3*(η + C/√t)*(w k + w k') := by
  obtain ⟨h₁,h₃⟩ := W k _ (ha k hk).1 (ha k hk).2
  have h₂ := (W k' _ (ha k' hk').1 (ha k' hk').2).1
  have he := h₃ k'
  rw [unit_radius hs,one_mul] at he
  refine weight_change h₁.wt h₂.wt (sqrt_pos_of_pos (zero_lt_one.trans_le h₁.time))
    h₁.size hη ?_ h₁.local_error h₂.local_error he
  exact (inner_le ..).trans (by rw [unit_radius hs,one_mul]; exact hv)

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem edgePrice_nonneg (hu : 0 ≤ U) (E : ℝ) (hd : 0 < d) (hc : 0 ≤ C) :
    0 ≤ edgePrice κ U E d C :=
  mul_nonneg hc (add_nonneg zero_le_one
    (mul_nonneg (stepCost_nonneg κ hu E hd) (expSeries_pos (remainderRate_pos (half_pos hd))).le))

def windowLoss (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (C E d t η : ℝ)
    (lo hi : κ → ℤ) :=
  C / √t + edgePrice κ (columnBudget φ) E d C *
    (2*sideRate lo hi + 4*Fintype.card κ*(3*(η + C/√t)))

include W in
theorem WindowLaw.box (ht : 0 < t) (hd : 0 < d) (hc : 0 ≤ C) (h : lo ≤ hi)
    (ha : AllSaddles P φ t K (latticeBox lo hi) v)
    (hn : 0 ≤ η) (hη : η ≤ 1) (hv : ∀ k ∈ latticeBox lo hi, ‖v k‖ ≤ η) :
    let w := windowWeight P s L M B t m φ v
    |inLevels G t m φ (latticeBox lo hi) - ∑ k ∈ latticeBox lo hi, w k| ≤
      windowLoss φ C E d t η lo hi * ∑ k ∈ latticeBox lo hi, w k := by
  dsimp only
  rw [windowLoss,add_mul,mul_assoc (edgePrice ..)]
  refine (W.boundary G ht ha).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (box_edge h (by positivity) ?_ ?_) (edgePrice_nonneg (columnBudget_pos _).le E hd hc)))
  · intro k hk
    exact (W k _ (ha k hk).1 (ha k hk).2).1.wt
  · intro k hk k' hk' hs
    exact W.edge_weight G ha hk hk' hs hη (hv k hk)

end

end Blocks

end
end
end PolynomialVisits
