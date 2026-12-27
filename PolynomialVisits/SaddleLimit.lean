module

public import PolynomialVisits.SaddleData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The relative individual-level asymptotic with the exact normalizing transform -/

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

def inversionFee (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (c : Constants I) (B R δ : ℝ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (l : κ → (Σ i, J i) → ℤ) :=
  inversionPrice κ (jointDecay J c R δ l)
    (totalNoise J c R δ (rowPrice c B 0) (columnBudget φ))

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] [DecidableEq κ] in
theorem undo_gauss {a x N h b : ℝ} (hx : 0 < x) (hN : 0 < N)
    (hc : h * |x * (exp (-a) * b) - 1/N| ≤ C) :
    h * |b - exp a/(x*N)| ≤ C*N * (exp a/(x*N)) := by
  have he : b - exp a/(x*N) = (x*(exp (-a)*b)-1/N)*(exp a/x) := by
    rw [exp_neg]
    field_simp
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < exp a/x),←mul_assoc]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq ?_)
  field_simp

include D hl in
theorem Prepared.saddle_atom (ht : poolClock J c B 0 ≤ t) (ht' : t ≤ M)
    (hY : Inside L t (joinBlocks m) (angle φ y) R δ) (hk : Saddle P φ t k y) :
    √t * |prob G.coupled (fun z ↦ planLevel P s L M B t m φ false z = k) -
      saddleWeight P s L M B t m φ y k| ≤
      inversionFee J c B R δ φ l * normalizer P φ y * saddleWeight P s L M B t m φ y k := by
  have he := (D.saddle_control G hl ht ht' hY).local_limit k (.inr hk)
  have ht₀ := zero_lt_one.trans_le ((poolClock_one ..).trans ht)
  have hh : Matching.center t (realImage φ (shifted P (angle φ y))) k = 0 := by
    rw [Matching.center,show t • realImage φ (shifted P (angle φ y)) = toRealVec k from hk,
      sub_self,smul_zero]
  rw [hh,G.level_weight t m y φ false k _ (fun z hz ↦ hz),gaussValue,
    zero_dotProduct] at he
  simp only [neg_zero,zero_div,exp_zero] at he
  unfold saddleWeight
  refine undo_gauss (by positivity) (normalizer_pos hl D.slopes_one y) ?_
  rw [neg_sub]
  exact he

omit [DecidableEq κ] [Nonempty I] in
theorem saddle_height (hY : Inside L t (joinBlocks m) (angle φ y) R δ)
    (hk : Saddle P φ t k y) (ht : 0 ≤ t) :
    toRealVec k ⬝ᵥ y ≤ ((∑ i, |slopes P i|) * exp R * R) * t := by
  have hR := (radius_pos _).trans hY.size
  rw [←show t • velocity P φ y = toRealVec k from hk,smul_dotProduct,smul_eq_mul,
    velocity,angle_dot,mul_comm _ t]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have hi := (coord_radius _ i).trans hY.size
  rw [shifted]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    ((le_abs_self _).trans hi)) (abs_nonneg _)) hi (abs_nonneg _) (by positivity)

end Blocks

end
end
end PolynomialVisits
