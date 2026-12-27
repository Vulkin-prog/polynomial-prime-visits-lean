module

public import PolynomialVisits.CharProducts
public import PolynomialVisits.TransformBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products on independent families and the projected covariance -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Matrix Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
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

structure Pools (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L t : ℝ)
    (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) (T : Finset ℕ) (c : Constants I)
    (R δ τ : ℝ) (costs : I → ℝ) (w₀ : ℝ) : Prop where
  slope : ∀ i j, 1 ≤ multiplicity (P i) j
  pool : ∀ i, Pool (P i) (s i) L t (m i) (sectionAt θ i) T (c.roots i) R δ τ (costs i) w₀

variable (Q : Pools P s L t m θ T c R δ τ costs w₀)

def shifted (P : ∀ i, J i → ℤ[X]) (θ : (Σ i, J i) → ℝ) :=
  fun i ↦ slopes P i * exp (θ i)

def wholeChar (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L t : ℝ)
    (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) (T : Finset ℕ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :=
  ∏ i, poolChar (P i) (s i) L t (m i) (sectionAt θ i) T (sectionAt (angle φ y) i)

def wholeMean (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L t : ℝ)
    (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) (T : Finset ℕ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :=
  ∑ i, poolMean (P i) (s i) L t (m i) (sectionAt θ i) T (sectionAt (angle φ y) i)

def degreeRate (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (R δ : ℝ) (i : I) :=
  dampingRate (J i) (c.roots i) R δ

def commonDamping (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (R δ : ℝ) :=
  commonRate (degreeRate J c R δ)

def totalNoise (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I)
    (R δ : ℝ) (costs : I → ℝ) (U : ℝ) :=
  ∑ i, (|meanBudget (J i) (c.roots i) R δ (costs i) * U| +
    |priceSecond (J i) (c.roots i) R δ (costs i) U * U^2| +
    |priceThree (J i) (c.roots i) R δ (costs i) * U^3|)

omit [Nonempty I] [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem totalNoise_nonneg (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I)
    (R δ : ℝ) (costs : I → ℝ) (U : ℝ) : 0 ≤ totalNoise J c R δ costs U :=
  sum_nonneg fun _ _ ↦ by positivity

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem commonDamping_pos (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I)
    (R : ℝ) (hδ : 0 < δ) (hc : ∀ i, 0 ≤ c.roots i) :
    0 < commonDamping J c R δ :=
  common_pos _ (fun i ↦ dampingRate_pos _ (hc i) hδ _)

omit [Nonempty I] in
theorem section_radius (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (i : I) :
    tiltRadius (sectionAt (angle φ y) i) ≤ columnBudget φ * ‖y‖ := by
  refine le_trans ?_ ((angle_radius φ y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg y)))
  rw [tiltRadius,tiltRadius,Fintype.sum_sigma]
  exact single_le_sum (f := fun i ↦ ∑ j : J i, |angle φ y ⟨i,j⟩|)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)

omit [Nonempty I] in
theorem powers_slope (P : ∀ i, J i → ℤ[X]) (θ : (Σ i, J i) → ℝ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :
    realImage φ (shifted P θ) ⬝ᵥ y =
      ∑ i, slopePower (P i) (sectionAt θ i) (sectionAt (angle φ y) i) 1 := by
  rw [angle_dot,Fintype.sum_sigma]
  simp only [slopePower,pow_one]
  rfl

omit [Nonempty I] in
theorem powers_form (P : ∀ i, J i → ℤ[X]) (θ : (Σ i, J i) → ℝ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :
    y ⬝ᵥ (diffusion φ (shifted P θ) *ᵥ y) =
      ∑ i, slopePower (P i) (sectionAt θ i) (sectionAt (angle φ y) i) 2 := by
  rw [diffusion_form,Fintype.sum_sigma]
  rfl

omit [Nonempty I] in
include Q in
theorem Pools.drift (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :
    |wholeMean P s L t m θ T φ y - τ * (realImage φ (shifted P θ) ⬝ᵥ y)| ≤
      totalNoise J c R δ costs (columnBudget φ) * w₀ * ‖y‖ := by
  rw [powers_slope,wholeMean,mul_sum,←sum_sub_distrib,totalNoise,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i _
  have hw := zero_le_one.trans (Q.pool i).multiplier
  refine ((Q.pool i).drift _).trans ?_
  have hU := columnBudget_pos φ
  rw [mul_assoc, mul_assoc (_ + _ + _)]
  refine le_trans (mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left
    (section_radius φ y i) hw) (mul_nonneg hw (radius_pos _)) (abs_nonneg _)) ?_
  rw [mul_left_comm w₀ (columnBudget φ),←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hw (norm_nonneg y))
  rw [abs_mul,abs_of_pos hU]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))

def jointDecay (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (R δ : ℝ)
    (l : κ → (Σ i, J i) → ℤ) := commonDamping J c R δ / 2 * decayRate l

include Q in
theorem Pools.normal [DecidableEq κ] (hl : Lifts φ l) (hy : ‖y‖ ≤ π) :
    Damped (wholeChar P s L t m θ T φ y)
      (Complex.exp (normalExponent (wholeMean P s L t m θ T φ y)
        (τ * (y ⬝ᵥ (diffusion φ (shifted P θ) *ᵥ y)))))
      (jointDecay J c R δ l * τ * ‖y‖^2)
      (totalNoise J c R δ costs (columnBudget φ) * (w₀ * ‖y‖^2 + τ * ‖y‖^3)) := by
  let a := commonDamping J c R δ
  have hc : ∀ i, 0 < degreeRate J c R δ i :=
    fun i ↦ dampingRate_pos _ (Q.pool i).roots.pos (Q.pool i).room.slack _
  have ha : 0 ≤ a := (common_pos _ hc).le
  have hh := Damped.product univ (fun i _ ↦
    (Q.pool i).normal (Q.slope i) ha (common_le _ hc i) (columnBudget_pos φ).le
      hy (section_radius φ y i))
  rw [Valuations.normal_sum univ (fun i ↦ poolMean (P i) (s i) L t (m i) (sectionAt θ i) T
    (sectionAt (angle φ y) i)) (fun i ↦ τ * slopePower (P i) (sectionAt θ i)
    (sectionAt (angle φ y) i) 2),←mul_sum,←powers_form] at hh
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hτ := zero_le_one.trans (Q.pool i₀).duration
  have hw := zero_le_one.trans (Q.pool i₀).multiplier
  refine hh.mono ?_ ?_
  · have hh' := mul_le_mul_of_nonneg_left (hl.torus hy)
      (mul_nonneg ha (div_nonneg hτ (by norm_num : (0:ℝ) ≤ 2)))
    rw [Fintype.sum_sigma] at hh'
    rw [←mul_sum]
    exact (le_of_eq (by unfold jointDecay; dsimp [a]; ring)).trans hh'
  · rw [totalNoise,sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_add,mul_assoc,mul_assoc (_ * _^3)]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))))
        (by positivity)
    · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (le_add_of_nonneg_left (by positivity))) (by positivity)

end Blocks

end
end
end PolynomialVisits
