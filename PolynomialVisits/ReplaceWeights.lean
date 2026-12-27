module

public import PolynomialVisits.PressureBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a transform error to a relative asymptotic for the nominal weights -/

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
variable {r ε : ℝ} {g : (κ → ℝ) → κ → ℝ}
    (Z : SaddleControl P φ K U ε g)

def nominalWeight (P : ∀ i, J i → ℤ[X]) (t : ℝ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (k : κ → ℤ) :=
  exp (t * pressure P φ y - toRealVec k ⬝ᵥ y) /
    (√t^Fintype.card κ * normalizer P φ y)

section
omit [Nonempty I]

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem replace_sum {β : Type*} {S : Finset β} {f g b : β → ℝ} {a x δ p : ℝ}
    (hf : ∀ k ∈ S, 0 ≤ g k)
    (he : ∀ k ∈ S, f k = exp (b k) * g k)
    (hb : ∀ k ∈ S, |b k| ≤ x) (hδ : x ≤ δ)
    (ha : 0 ≤ a) (hh : |p - ∑ k ∈ S, f k| ≤ a * ∑ k ∈ S, f k) :
    |p - ∑ k ∈ S, g k| ≤ exp δ * (a+x) * ∑ k ∈ S, g k := by
  have hm : ∑ k ∈ S, f k ≤ exp δ * ∑ k ∈ S, g k := by
    rw [mul_sum]
    exact sum_le_sum fun k hk ↦ by
      rw [he k hk]
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr ((le_abs_self _).trans ((hb k hk).trans hδ))) (hf k hk)
  have hn : |(∑ k ∈ S, f k) - ∑ k ∈ S, g k| ≤ exp δ * x * ∑ k ∈ S, g k := by
    rw [←sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k hk ↦ ?_)
    rw [he k hk,←sub_one_mul,abs_mul,abs_of_nonneg (hf k hk)]
    exact mul_le_mul_of_nonneg_right ((exp_linear _).trans
      (mul_le_mul (exp_le_exp.mpr ((hb k hk).trans hδ)) (hb k hk) (abs_nonneg _)
        (exp_pos _).le)) (hf k hk)
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (hh.trans (mul_le_mul_of_nonneg_left hm ha)) hn).trans_eq (by ring))

theorem weight_identity (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (k : κ → ℤ) :
    saddleWeight P s L M B t m φ y k =
      exp (fullK P s L M B t m (angle φ y) - t*pressure P φ y) * nominalWeight P t φ y k := by
  rw [saddleWeight,nominalWeight,←mul_div_assoc,←exp_add]
  congr 2
  ring

omit [DecidableEq κ] in
theorem windowLoss_nonnegative (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (E t : ℝ)
    (hc : 0 ≤ C) (hd : 0 < d) (h : lo ≤ hi) (hη : 0 ≤ η) :
    0 ≤ windowLoss φ C E d t η lo hi := by
  have he := edgePrice_nonneg (κ := κ) (columnBudget_pos φ).le E hd hc
  have hs : 0 ≤ sideRate lo hi := sum_nonneg fun i _ ↦ inv_nonneg.mpr (thickness_pos h i).le
  unfold windowLoss
  positivity

include W Z in
theorem WindowLaw.repriced (ht : 0 < t) (hd : 0 < d) (hc : 0 ≤ C) (h : lo ≤ hi)
    (hu : 0 ≤ U) (h₀ : 0 ≤ η) (hη : η ≤ ε) (hs : U * η ≤ 1)
    (ha : Around P φ t η (latticeBox lo hi)) {x δ : ℝ} (hδ : x ≤ δ)
    (hb : ∀ y, ‖y‖ ≤ U * η →
      |fullK P s L M B t m (angle φ y) - t * pressure P φ y| ≤ x) :
    let w := fun k ↦ nominalWeight P t φ (g (t⁻¹ • toRealVec k)) k
    |inLevels G t m φ (latticeBox lo hi) - ∑ k ∈ latticeBox lo hi, w k| ≤
      exp δ * (windowLoss φ C E d t (U*η) lo hi + x) *
        ∑ k ∈ latticeBox lo hi, w k := by
  have he := W.moderate G Z ht hd hc h hu h₀ hη hs ha
  have hv := (Z.levels ht hu hη ha).2
  refine replace_sum (f := windowWeight P s L M B t m φ (fun k ↦ g (t⁻¹ • toRealVec k)))
    (b := fun k ↦ fullK P s L M B t m (angle φ (g (t⁻¹ • toRealVec k))) -
      t * pressure P φ (g (t⁻¹ • toRealVec k))) (fun _ _ ↦ ?_)
    (fun _ _ ↦ weight_identity ..) (fun k hk ↦ hb _ (hv k hk)) hδ
    (windowLoss_nonnegative φ E t hc hd h (mul_nonneg hu h₀)) he
  unfold nominalWeight normalizer
  positivity

end

end Blocks

end
end
end PolynomialVisits
