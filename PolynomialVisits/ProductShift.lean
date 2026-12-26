module

public import PolynomialVisits.ProductCounts
public import PolynomialVisits.WeightedProjection
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tensorization of the common shift and its summable discrepancies -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

universe u v w z

variable {I : Type z} [Fintype I] {Ω : I → Type w}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

variable {J : I → Type u} [∀ i, Fintype (J i)]
  {β : Type v} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {κ : Type*} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
open ProbabilityTheory

variable {r : ∀ i, J i → ℕ → ℝ≥0} {N : ∀ i, J i → ℕ → Ω i → ℕ}
  {U : ∀ i, Ω i → J i → ℤ} {Z : ∀ i, ℕ → Ω i → J i → ℤ}
  {L M h : ℕ} {S : Finset ℕ} {C D B : I → ℝ}
  {b : ∀ i, J i → ℝ} {F H δ : ℝ}

def joinShift (U : ∀ i, Ω i → J i → ℤ) (x : ∀ i, Ω i) :=
  joinBlocks (fun i ↦ U i (x i))

def joinActual (Z : ∀ i, ℕ → Ω i → J i → ℤ) (j : ℕ) (x : ∀ i, Ω i) :=
  joinBlocks (fun i ↦ Z i j (x i))

omit [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)] in
theorem product_shift (hu : ∀ i, ShiftMoment (μ i) (U i) (C i)) :
    ShiftMoment (Measure.pi μ) (joinShift U) (∏ i, C i) := by
  let f (i : I) (x : Ω i) := (32:ℝ)^length₁ (U i x)
  have he (z : ∀ i, Ω i) : (32:ℝ)^length₁ (joinShift U z) = ∏ i, f i (z i) := by
    unfold f
    rw [length₁,Fintype.sum_sigma,Finset.prod_pow_eq_pow_sum]
    rfl
  unfold ShiftMoment
  simp_rw [he]
  refine ⟨Integrable.fintype_prod_dep (f := f) fun i ↦ (hu i).1,?_⟩
  rw [integral_fintype_prod_eq_prod f]
  exact prod_le_prod₀ (fun i _ ↦ integral_nonneg (fun _ ↦ by unfold f; positivity))
    (fun i _ ↦ (hu i).2)

theorem sum_sqrt_larger {g : I → ℝ} (hg : ∀ i, 0 ≤ g i) :
    √(∑ i, g i) ≤ ∑ i, √(g i) := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [sq,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  refine le_trans (le_of_eq (mul_self_sqrt (hg i)).symm) ?_
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i ↦ √(g i))
    (fun _ _ ↦ sqrt_nonneg _) (mem_univ i)) (sqrt_nonneg _)

omit [∀ i, Fintype (J i)] in
theorem product_mismatch (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (N : ∀ i, J i → ℕ → Ω i → ℕ) (U : ∀ i, Ω i → J i → ℤ)
    (Z : ∀ i, ℕ → Ω i → J i → ℤ) (j : ℕ) :
    √(mismatch (Measure.pi μ) (joinProcess N) (joinShift U) (joinActual Z) j) ≤
      ∑ i, √(mismatch (μ i) (N i) (U i) (Z i) j) := by
  let E (i : I) := {x | Z i j x ≠ liftN (N i) j x + U i x}
  have he : {x | joinActual Z j x ≠ liftN (joinProcess N) j x + joinShift U x} ⊆
      ⋃ i, Function.eval i ⁻¹' E i := by
    intro x h'
    by_contra hn
    refine h' (funext fun p ↦ ?_)
    have hu : x p.1 ∉ E p.1 := fun hh ↦ hn (Set.mem_iUnion.mpr ⟨p.1,hh⟩)
    exact congrFun (not_ne_iff.mp hu) p.2
  refine (sqrt_le_sqrt ((measureReal_mono he).trans
    (measureReal_iUnion_fintype_le _))).trans ?_
  refine (sum_sqrt_larger (fun _ ↦ measureReal_nonneg)).trans_eq ?_
  exact sum_congr rfl fun i _ ↦ congrArg Real.sqrt
    ((measurePreserving_eval μ i).measureReal_preimage
      (Set.to_countable (E i)).measurableSet.nullMeasurableSet)

theorem product_joint (hj : ∀ i, Joint (μ i) (r i) (N i) (U i) (Z i) L M h S δ
      (B i) (C i) (D i))
    (hl : 1 ≤ L) (hs : S ⊆ Icc L M) (hd : 0 < δ) (hg : ∀ j ∈ S, 2 ≤ δ*j)
    (hh : 0 < H) (hb : ∀ i, B i ≤ H) :
    Joint (Measure.pi μ) (joinBlocks r) (joinProcess N) (joinShift U) (joinActual Z)
      L M h S δ H (∏ i, C i) (∑ i, D i) := by
  refine ⟨join_counts (fun i ↦ (hj i).model),
    ⟨hl,fun p ↦ (hj p.1).rates.pos p.2,fun p ↦ (hj p.1).rates.mono p.2,
     fun p ↦ (hj p.1).rates.grow p.2⟩,hs,hd,
    fun j h p ↦ (hj p.1).small j h p.2,hg,hh,fun j h p ↦ ?_,
    fun _ _ _ ↦ Measurable.of_discrete,fun _ _ ↦ Measurable.of_discrete,
    prod_nonneg (fun i _ ↦ (hj i).nonneg),product_shift (fun i ↦ (hj i).moment),
    Measurable.of_discrete,?_⟩
  · exact ((hj p.1).upper j h p.2).trans
      (mul_le_mul_of_nonneg_right (hb p.1) (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum (fun j _ ↦ product_mismatch μ N U Z j)) ?_
  rw [sum_comm]
  exact sum_le_sum (fun i _ ↦ (hj i).matched)

end
end
end PolynomialVisits
