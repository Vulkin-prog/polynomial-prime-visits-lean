module

public import PolynomialVisits.PlanProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent plans, active cumulants and the two exponential weights -/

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

def sectionAt {α : Type*} (f : (Σ i, J i) → α) (i : I) := fun j ↦ f ⟨i,j⟩

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem part_inside (h : Inside L t (joinBlocks m) θ R δ) (i : I) :
    Inside L t (m i) (sectionAt θ i) R δ := by
  refine ⟨le_trans ?_ h.size,h.slack,h.width,fun p hp hx ↦ le_trans ?_ (h.bound p hp hx)⟩
  · rw [tiltRadius,tiltRadius,Fintype.sum_sigma]
    exact single_le_sum (f := fun i ↦ ∑ j : J i, |θ ⟨i,j⟩|)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)
  · rw [lambdaPlus,lambdaPlus,Fintype.sum_sigma]
    exact single_le_sum (f := fun j ↦ lambdaPlus (m j) (sectionAt θ j))
      (fun _ _ ↦ (lambda_bounds ..).1) (mem_univ i)

def fullK (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) :=
  ∑ i, cumulant (P i) (s i) L t (m i) (sectionAt θ i) (observed L M B)

def errorsAt (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B : ℝ)
    (i : I) (z : Pair J L M B i) := discrepancy (P i) (s i) z

def totalD (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B : ℝ) (z : Plans J L M B) :=
  ∑ i, errorsAt P s L M B i (z i)

def planArray (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B : ℝ)
    (actualSide : Bool) (i : I) (z : Pair J L M B i) :=
  if actualSide then listing (P i) (s i) (observed L M B) z.1 else z.2

def planCount (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (actualSide : Bool) (i : I) (z : Pair J L M B i) :=
  cutSum L t (Valuations.score (m i)) (planArray P s L M B actualSide i z)

def planLevel (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (actualSide : Bool) (z : Plans J L M B) :=
  φ (joinBlocks fun i ↦ planCount P s L M B t m actualSide i (z i))

def Coupling.tilt (t : ℝ) (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ)
    (actualSide : Bool) (i : I) (z : Pair J L M B i) :=
  if actualSide then (G.plans i).charged L t (m i) (sectionAt θ i) z
  else (G.plans i).bias L t (m i) (sectionAt θ i) z

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ] in
theorem Coupling.tilt_formula (t : ℝ) (m : ∀ i, J i → Bool)
    (θ : (Σ i, J i) → ℝ) (actualSide : Bool) (z : Plans J L M B) :
    massProduct (G.tilt t m θ actualSide) z = G.coupled z *
      exp (toRealVec (joinBlocks fun i ↦ planCount P s L M B t m actualSide i (z i)) ⬝ᵥ θ -
        fullK P s L M B t m θ) := by
  have he : toRealVec (joinBlocks fun i ↦ planCount P s L M B t m actualSide i (z i)) ⬝ᵥ θ =
      ∑ i, potential L t (m i) (sectionAt θ i) (planArray P s L M B actualSide i (z i)) := by
    rw [dotProduct,Fintype.sum_sigma]
    rfl
  rw [he,fullK,←sum_sub_distrib,exp_sum,coupled,massProduct,massProduct,←prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by cases actualSide <;> rfl

omit [DecidableEq κ] in
theorem Coupling.level_weight (t : ℝ) (m : ∀ i, J i → Bool) (y : κ → ℝ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (actualSide : Bool) (k : κ → ℤ)
    (Q : Plans J L M B → Prop) (hQ : ∀ z, Q z → planLevel P s L M B t m φ actualSide z = k) :
    prob (massProduct (G.tilt t m (angle φ y) actualSide)) Q =
      exp (toRealVec k ⬝ᵥ y - fullK P s L M B t m (angle φ y)) * prob G.coupled Q := by
  rw [prob,prob,←tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  by_cases h : Q z
  · rw [part,ite_eq_left h,part,ite_eq_left h,G.tilt_formula,←hQ z h,planLevel,
      ←realImage_int,angle_dot]
    exact mul_comm _ _
  simp [part,h]

end Blocks

end
end
end PolynomialVisits
