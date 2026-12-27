module

public import PolynomialVisits.LatticeBoundary
public import PolynomialVisits.MeanTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coordinate displacement and boundary incidence under the coupling -/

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

section
omit [Nonempty I]

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem totalD_integer (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (z : Plans J L M B) : ∃ n : ℕ, totalD P s L M B z = n := by
  choose x hx using fun i ↦ discrepancy_integer (P i) (s i) (z i)
  exact ⟨∑ i, x i,by simp [totalD,errorsAt,hx]⟩

omit [DecidableEq κ] in
theorem projected_phase (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (t : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (y : κ → ℝ) (b : Bool) (z : Plans J L M B) :
    toRealVec (planLevel P s L M B t m φ b z) ⬝ᵥ y =
      phase P s L M B t m (angle φ y) b z := by
  rw [planLevel,←realImage_int,angle_dot]
  rfl

theorem level_gap (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (t : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (z : Plans J L M B) (a : κ) :
    ((planLevel P s L M B t m φ true z a - planLevel P s L M B t m φ false z a).natAbs:ℝ)
      ≤ columnBudget φ * totalD P s L M B z := by
  let v : κ → ℝ := Pi.single a 1
  have he (k : κ → ℤ) : toRealVec k ⬝ᵥ v = k a := by
    rw [dotProduct,sum_eq_single a]
    · simp [v,toRealVec]
    · intro i _ hi
      simp [v,Pi.single_eq_of_ne hi]
    simp
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,←he,←he,projected_phase,projected_phase]
  refine (phase_gap P s t m _ z).trans (mul_le_mul_of_nonneg_right ?_
    (discrepancy_nonnegative P s z))
  have hv : ‖v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    by_cases h : i = a <;> simp [v,h,Pi.single_eq_of_ne]
  have hu : 0 ≤ ∑ i, columnSize φ i := sum_nonneg fun _ _ ↦ columnSize_nn ..
  exact (angle_radius φ v).trans ((mul_le_of_le_one_right hu hv).trans
    (le_add_of_nonneg_left zero_le_one))

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Fintype I] [∀ i, Fintype (J i)] in
theorem box_inner {w : κ → ℤ} (hw : w ∈ shiftBox κ x₀) (hx : 0 ≤ x₀) (y : κ → ℝ) :
    |toRealVec w ⬝ᵥ y| ≤ tiltRadius y * x₀ := by
  rw [dotProduct_comm]
  refine (inner_le ..).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hx).mpr fun a ↦ ?_) (radius_pos _))
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hw a)
  have he : |w a| ≤ (⌊x₀⌋₊:ℤ) := abs_le.mpr ⟨h₁,h₂⟩
  rw [Real.norm_eq_abs]
  exact (show |(w a:ℝ)| ≤ (⌊x₀⌋₊:ℝ) by exact_mod_cast he).trans (Nat.floor_le hx)

end

end Blocks

end
end
end PolynomialVisits
