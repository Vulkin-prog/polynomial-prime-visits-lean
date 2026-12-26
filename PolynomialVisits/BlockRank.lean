module

public import PolynomialVisits.BlockCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The dimensions in successive conditional bounds add up to the full output rank -/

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

def emptyRow (ι : Type*) : Row ι :=
  ⟨0,0,fun _ ↦ ⟨0,Subsingleton.elim ..⟩⟩

theorem block_rank (hg : generating S f) :
    ∃ r : ∀ i, Row (J i),
    ∀ {Ω : I → Type w} [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)]
      [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
      [∀ i, IsProbabilityMeasure (μ i)] (X : ∀ i, Ω i → J i → ℤ)
      (E : ∀ i, Set (Ω i)) {a : I → ℝ} {t : ℝ},
      1 ≤ t → (∀ i ∈ S, 0 ≤ a i) →
      (∀ i ∈ S, ∀ k, t^(r i).d * (μ i).real {b | b ∈ E i ∧ (r i).map (X i b) = k} ≤ a i) →
      ∀ y, t^finrank ℚ V * (Measure.pi μ).real (atLevel S f X E y) ≤ ∏ i ∈ S, a i := by
  induction S using Finset.induction_on generalizing V with
  | empty =>
    have he : (⊥ : Submodule ℚ V) = ⊤ := hg _ (by simp)
    have h₀ : finrank ℚ V = 0 := by
      have ha := congrArg (fun U : Submodule ℚ V ↦ finrank ℚ U) he
      simpa using ha.symm
    refine ⟨fun i ↦ emptyRow _,?_⟩
    intro Ω _ _ _ μ _ X E a t ht ha hb y
    rw [h₀,pow_zero,one_mul,prod_empty]
    exact measureReal_le_one
  | @insert i T hi ih =>
    let W := imageSpace (f i)
    obtain ⟨r,hr⟩ := ih (generating_step hg)
    obtain ⟨q,hq,he⟩ := image_row (f i)
    refine ⟨Function.update r i q,?_⟩
    intro Ω _ _ _ μ _ X E a t ht ha hb y
    have hc := ha i (mem_insert_self ..)
    have hp := hb i (mem_insert_self ..)
    rw [Function.update_self] at hp
    have hw := block_condition (μ := μ) (E := E) (X := X) hi hc ht hq he hp y
    have hu := hr μ X E ht (fun j hj ↦ ha j (mem_insert_of_mem hj)) (by
      intro j hj
      have hh := hb j (mem_insert_of_mem hj)
      rwa [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)] at hh) (W.mkQ y)
    rw [←W.finrank_quotient_add_finrank,pow_add,mul_assoc,prod_insert hi]
    refine le_trans (mul_le_mul_of_nonneg_left hw (by positivity)) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu hc

end
end
end PolynomialVisits
