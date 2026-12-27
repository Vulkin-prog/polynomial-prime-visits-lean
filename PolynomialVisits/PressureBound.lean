module

public import PolynomialVisits.PoolLog
public import PolynomialVisits.ModerateWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transform replacement with bounded exceptional sums or without them -/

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

def pressureCost (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (B A : ℝ) :=
  ∑ i, |rowLogCost (J i) (c.roots i) (rowPrice c B A i)|

def carrierCap (c : Constants I) := 2 * ∑ i, |c.carriers i|

section
omit [Nonempty I]

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem pressureCost_nonneg (J : I → Type*) [∀ i, Fintype (J i)]
    (c : Constants I) (B A : ℝ) : 0 ≤ pressureCost J c B A :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

include D in
omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem Prepared.covered_square (hz : L^2 ≤ cutAt (exp L) t) :
    Covered P s (observed L t B) (carrierCap c) := by
  intro i
  have ha := D.constants i
  obtain ⟨d,hd,he⟩ := (D.data i).carrier
  refine ⟨d,hd,le_trans (bad_above_square hd.1 (zero_lt_one.trans_le D.length) he
    (fun p hx ↦ (mem_observed.mp hx).1) (fun p hx ↦ hz.trans (mem_observed.mp hx).2.1.le)) ?_⟩
  exact (div_le_self (by positivity) D.length).trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (single_le_sum (f := fun i ↦ |c.carriers i|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ i))) (by norm_num))

omit [DecidableEq κ] in
theorem pressure_eq (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (y : κ → ℝ) :
    pressure P φ y = ∑ i, rowPressure (P i) (sectionAt (angle φ y) i) := by
  rw [pressure,Fintype.sum_sigma]
  rfl

include D in
omit [DecidableEq κ] in
theorem Prepared.pressure_estimate (ht' : t ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1/8)
    (hy : columnBudget φ * ‖y‖ ≤ r)
    (Q : Pools P s L t m (angle φ y) (observed L t B) c (1/8) (1/4) t (rowPrice c B A) w₀) :
    |fullK P s L M B t m (angle φ y) - t * pressure P φ y| ≤
      pressureCost J c B A * (r + r^2*w₀) := by
  rw [fullK,pressure_eq,mul_sum,←sum_sub_distrib,pressureCost,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦ ?_)
  rw [(Q.pool i).roots.active_only (zero_lt_one.trans_le D.length) ht']
  have hw := zero_le_one.trans (Q.pool i).multiplier
  exact ((Q.pool i).small_log hr hr' ((section_radius _ _ _).trans hy)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

omit [DecidableEq κ] in
theorem angle_budget (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :
    tiltRadius (angle φ y) ≤ columnBudget φ * ‖y‖ :=
  (angle_radius φ y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg y))

include D in
omit [DecidableEq κ] in
theorem Prepared.pressure_error (ht : poolClock J c B 0 ≤ t) (ht' : t ≤ M)
    (hr : 0 ≤ r) (hr' : r ≤ 1/8) (hy : columnBudget φ * ‖y‖ ≤ r) (m : ∀ i, J i → Bool) :
    |fullK P s L M B t m (angle φ y) - t * pressure P φ y| ≤
      pressureCost J c B 0 * (r + r^2*driftScale t) :=
  D.pressure_estimate ht' hr hr' hy (D.saddle_pool ht ht'
    (tiny_inside hr' ((angle_budget φ y).trans hy) L t (joinBlocks m)))

include D in
omit [DecidableEq κ] in
theorem Prepared.covered_pressure (ht : poolClock J c B A ≤ t) (ht' : t ≤ M)
    (hC : Covered P s (observed L t B) A)
    (hr : 0 ≤ r) (hr' : r ≤ 1/8) (hy : columnBudget φ * ‖y‖ ≤ r) (m : ∀ i, J i → Bool) :
    |fullK P s L M B t m (angle φ y) - t * pressure P φ y| ≤
      2 * pressureCost J c B A * r := by
  have he := D.pressure_estimate ht' hr hr' hy (D.covered_pool ht ht'
    (tiny_inside hr' ((angle_budget φ y).trans hy) L t (joinBlocks m)) hC)
  rw [mul_right_comm 2,mul_comm (2*r)]
  exact he.trans (mul_le_mul_of_nonneg_left (by nlinarith) (pressureCost_nonneg J c B A))

end

end Blocks

end
end
end PolynomialVisits
