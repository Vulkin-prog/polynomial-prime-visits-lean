module

public import PolynomialVisits.BlockLate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The joint log generating function and the local estimates of Proposition 3.1 -/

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

variable [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ]
  {R δ x₀ D₀ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ}
  {r : ∀ i, PolynomialVisits.Row (J i)}
  {l : ∀ i, Fin (r i).d → J i → ℤ}

variable [Nonempty I]
  (hs : WeightedScheme (Pair J L M B) φ r) (hl : ∀ i, Lifts (r i).map (l i))
  (hI : Inside L t (joinBlocks m) θ R δ)

variable (ht : threshold J c σ B R δ ≤ t) (ht' : t ≤ M)
  (hx : 0 ≤ x₀) (hx' : x₀ ≤ t^2)
  (hY : Inside L t (joinBlocks m) (angle φ y) R δ)

include D hI in
omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem Prepared.tilted_mass :
    HasSum (massProduct (G.tilt t m θ false)) 1 :=
  probability_product (fun i ↦ (G.plans i).bias_mass
    (D.data i).sample.scale.roots (part_inside hI i)) (D.tilt_weight G hI false)

include D hY in
omit [DecidableEq κ] [Nonempty I] in
theorem Prepared.mgf :
    HasSum (fun z ↦ G.coupled z * exp (toRealVec (planLevel P s L M B t m φ false z) ⬝ᵥ y))
      (exp (fullK P s L M B t m (angle φ y))) := by
  have he := (D.tilted_mass G hY).mul_right (exp (fullK P s L M B t m (angle φ y)))
  rw [one_mul] at he
  refine he.congr_fun fun z ↦ ?_
  rw [G.tilt_formula,mul_assoc,←exp_add,sub_add_cancel,planLevel,←realImage_int,angle_dot]
  rfl

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] [Fintype I] in
theorem errorsAt_nonneg (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B : ℝ)
    (i : I) (z : Pair J L M B i) : 0 ≤ errorsAt P s L M B i z :=
  distance_nonneg (listing (P i) (s i) _ z.1) z.2

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem errorsAt_le (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B : ℝ)
    (i : I) (z : Plans J L M B) : errorsAt P s L M B i (z i) ≤ totalD P s L M B z :=
  single_le_sum (f := fun i ↦ errorsAt P s L M B i (z i))
    (fun _ _ ↦ errorsAt_nonneg ..) (mem_univ i)

def localFee {r : ∀ i, PolynomialVisits.Row (J i)} (c : Constants I)
    (l : ∀ i, Fin (r i).d → J i → ℤ) (κ : Type*) [Fintype κ] (σ B R δ D₀ : ℝ) :=
  jointPeak (r := r) c l σ B R δ + latePeak J c κ σ B R D₀

include D hs hl ht ht' hx hx' hY in
omit [DecidableEq κ] in
theorem Prepared.tiltlocal (actualSide : Bool) (k : κ → ℤ) (hD : 0 ≤ D₀)
    (hk : actualSide = true → toRealVec k ⬝ᵥ y ≤ D₀*t) :
    √t ^ Fintype.card κ * prob G.coupled (fun z ↦
        planLevel P s L M B t m φ actualSide z = k ∧ x₀ ≤ totalD P s L M B z) ≤
      localFee (r := r) c l κ σ B R δ D₀ *
        exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y -
          jointRate J σ B * x₀ * log (2+x₀)) := by
  let b := toRealVec k ⬝ᵥ y - fullK P s L M B t m (angle φ y)
  have hu := D.short_fibre G hs hl ht ht' hx hx' hY actualSide k
  apply le_of_mul_le_mul_left _ (exp_pos b)
  rw [mul_left_comm (exp b) (localFee ..),←exp_add,
    show b + (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y -
      jointRate J σ B * x₀ * log (2+x₀)) = -(jointRate J σ B * x₀ * log (2+x₀)) by
        unfold b; ring,localFee,add_mul]
  cases actualSide
  · have hh := latePeak_nonneg (J := J) (c := c) (κ := κ) (R := R)
      (D₀ := D₀) D.sigma D.base
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hh (exp_pos _).le)
    simpa only [allowedAt,Bool.false_eq_true,↓reduceIte,forall_const,true_and] using! hu
  · have hv' := D.late G hY ht ht' hx hx' κ hD (hk rfl)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (G.coupled_weight.union_le
        (H := fun z ↦ (∀ i, allowedAt P s L M B t true i (z i)) ∧
          planLevel P s L M B t m φ true z = k ∧ x₀ ≤ totalD P s L M B z)
        (K := fun z ↦ t^2 ≤ totalD P s L M B z) ?_) (by positivity)) (exp_pos _).le) ?_
    · intro z h'
      exact (le_total (totalD P s L M B z) (t^2)).imp_left fun hu' ↦
        ⟨fun i ↦ (errorsAt_le P s L M B i z).trans hu',h'⟩
    rw [mul_add,mul_add]
    exact add_le_add hu hv'

end Blocks

end
end
end PolynomialVisits
