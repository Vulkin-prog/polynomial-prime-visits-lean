module

public import PolynomialVisits.BlockRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Peak estimates for projections mixing the coordinates of independent observations -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

universe u v w z

variable {I : Type z} [Fintype I] [DecidableEq I] {Ω : I → Type w}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

variable {V : Type v} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {J : I → Type u} [∀ i, Fintype (J i)]
  {S : Finset I} {f : ∀ i, (J i → ℤ) →+ V} {i : I} {t : ℝ} {a : I → ℝ}
  {X : ∀ i, Ω i → J i → ℤ} {E : ∀ i, Set (Ω i)}
open Module Submodule
variable {κ : Type*} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}

def joinBlocks {α : Type*} (x : ∀ i, J i → α) : (Σ i, J i) → α :=
  fun p ↦ x p.1 p.2

def insertBlock (J : I → Type*) (i : I) : (J i → ℤ) →+ ((Σ i, J i) → ℤ) where
  toFun x := joinBlocks (J := J) (Pi.single i x)
  map_zero' := by simp; rfl
  map_add' x y := by
    funext p
    by_cases h : p.1 = i
    · obtain ⟨j,k⟩ := p
      change j = i at h
      subst j
      simp [joinBlocks]
    simp [joinBlocks,Pi.single_eq_of_ne h]

omit [∀ i, Fintype (J i)] in
theorem sum_insertBlock (x : ∀ i, J i → ℤ) :
    ∑ i, insertBlock J i (x i) = joinBlocks x := by
  funext p
  rw [Finset.sum_apply,sum_eq_single_of_mem p.1 (mem_univ _)]
  · simp [insertBlock,joinBlocks]
  exact fun j _ hj ↦ by simp [insertBlock,joinBlocks,Pi.single_eq_of_ne (Ne.symm hj)]

def rationalVector (κ : Type*) : (κ → ℤ) →+ (κ → ℚ) where
  toFun y a := y a
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def rationalBlock (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (i : I) :=
  ((rationalVector κ).comp φ).comp (insertBlock J i)

omit [Fintype κ] [∀ i, Fintype (J i)] in
theorem rational_sum (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (x : ∀ i, J i → ℤ) :
    ∑ i, rationalBlock φ i (x i) = rationalVector κ (φ (joinBlocks x)) := by
  simp only [rationalBlock,AddMonoidHom.comp_apply,←map_sum,sum_insertBlock]

omit [∀ i, Fintype (J i)] in
theorem rational_generating (h : Function.Surjective φ) :
    generating univ (rationalBlock φ) := by
  intro W hw
  have he (y : κ → ℤ) : rationalVector κ y ∈ W := by
    obtain ⟨x,rfl⟩ := h y
    rw [show x = joinBlocks (J := J) (fun i j ↦ x ⟨i,j⟩) from rfl,←rational_sum]
    exact W.sum_mem (fun j _ ↦ hw j (mem_univ _) _)
  apply eq_top_iff.mpr
  intro y _
  rw [←(Pi.basisFun ℚ κ).sum_repr y]
  refine W.sum_mem fun i _ ↦ W.smul_mem _ ?_
  rw [Pi.basisFun_apply,show (Pi.single i 1 : κ → ℚ) = rationalVector κ (Pi.single i 1) by
    ext j; by_cases h : j = i <;> simp [rationalVector,h]]
  exact he _

/-- For a fixed surjective projection one may choose one integer
projection per block in advance, independently of the laws, events and
scale. The resulting product of local estimates retains the whole
exponent, with no logarithmic losses or compatibility assumptions on
the directions in different blocks. -/
theorem projection_scheme (h : Function.Surjective φ) :
    ∃ r : ∀ i, Row (J i),
    ∀ {Ω : I → Type w} [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)]
      [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
      [∀ i, IsProbabilityMeasure (μ i)] (X : ∀ i, Ω i → J i → ℤ)
      (E : ∀ i, Set (Ω i)) {a : I → ℝ} {t : ℝ},
      1 ≤ t → (∀ i, 0 ≤ a i) →
      (∀ i, ∀ k, t^(r i).d * (μ i).real {b | b ∈ E i ∧ (r i).map (X i b) = k} ≤ a i) →
      ∀ k, t^Fintype.card κ * (Measure.pi μ).real
        {z | (∀ i, z i ∈ E i) ∧ φ (joinBlocks (fun i ↦ X i (z i))) = k} ≤ ∏ i, a i := by
  obtain ⟨r,hr⟩ := block_rank (rational_generating h)
  refine ⟨r,?_⟩
  intro Ω _ _ _ μ _ X E a t ht ha hb k
  have hw := hr μ X E ht (fun i _ ↦ ha i) (fun i _ ↦ hb i) (rationalVector κ k)
  rw [finrank_pi] at hw
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) hw
  intro z hz
  exact ⟨fun i _ ↦ hz.1 i,
    (rational_sum φ (fun i ↦ X i (z i))).trans (congrArg (rationalVector κ) hz.2)⟩

end
end
end PolynomialVisits
