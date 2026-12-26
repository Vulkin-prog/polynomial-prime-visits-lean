module

public import PolynomialVisits.BlockRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of simultaneous exceptional events under a product measure -/

namespace PolynomialVisits.Blocks
open Finset Filter Real Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Classical Topology NNReal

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



def inSome (E : ∀ i, Set (Ω i)) : Set (∀ i, Ω i) :=
  {z | ∃ i, z i ∈ E i}

omit [Fintype I] [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)] in
theorem inSome_eq (E : ∀ i, Set (Ω i)) :
    inSome E = ⋃ i, Function.eval i ⁻¹' E i := by
  ext z
  simp [inSome]

theorem inSome_le (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, Set (Ω i)) :
    (Measure.pi μ).real (inSome E) ≤ ∑ i, (μ i).real (E i) := by
  rw [inSome_eq]
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  exact sum_congr rfl fun i _ ↦ (measurePreserving_eval μ i).measureReal_preimage
    (Set.to_countable (E i)).measurableSet.nullMeasurableSet

variable [Nonempty I] {d Q : I → ℝ} (hd : ∀ i, 0 < d i)

include hd in
theorem joint_point {X : ∀ i, Ω i → J i → ℤ}
    (h : ∀ i k, (μ i).real {z | X i z = k} ≤ Q i * loss (d i) (radius k))
    (x : (Σ i, J i) → ℤ) :
    (Measure.pi μ).real {z | joinShift X z = x} ≤
      (∑ i, |Q i|) * loss (commonRate d) (radius x) := by
  obtain ⟨i,hi⟩ := radius_block x
  let k := fun b ↦ x ⟨i,b⟩
  let E := {z | X i z = k}
  have hh : {z | joinShift X z = x} ⊆ Function.eval i ⁻¹' E :=
    fun z hz ↦ funext fun b ↦ congrFun (show joinShift X z = x from hz) ⟨i,b⟩
  refine (measureReal_mono hh).trans ?_
  rw [(measurePreserving_eval μ i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet]
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  exact (h i k).trans (mul_le_mul ((le_abs_self _).trans (single_le_sum
    (f := fun i ↦ |Q i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)))
    (loss_resize hn (radius_nonneg _) (radius_nonneg _) (common_pos d hd).le hi (common_mul d i))
    (exp_pos _).le (sum_nonneg fun _ _ ↦ abs_nonneg _))

include hd in
theorem joint_large {E : ∀ i, Set (Ω i)} {t L : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    (h : ∀ i, (μ i).real (E i) ≤ Q i * (normalLoss (d i) t + 1/L)) :
    (Measure.pi μ).real (inSome E) ≤ (∑ i, |Q i|) * (normalLoss (commonRate d) t + 1/L) := by
  rw [sum_mul]
  refine (inSome_le μ E).trans (sum_le_sum fun i _ ↦ (h i).trans ?_)
  refine mul_le_mul (le_abs_self _) (add_le_add_left ?_ _) (add_nonneg
    (normalLoss_pos ..).le (by positivity)) (abs_nonneg _)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (common_le d hd i) (sq_nonneg _)) (log_nonneg (by linarith))))

omit [Nonempty I] in
theorem joint_sqrt {S : Finset ℕ} {E : ∀ i, ℕ → Set (Ω i)}
    (h : ∀ i, ∑ j ∈ S, √((μ i).real (E i j)) ≤ Q i) :
    ∑ j ∈ S, √((Measure.pi μ).real (inSome fun i ↦ E i j)) ≤ ∑ i, Q i := by
  refine le_trans (sum_le_sum fun j _ ↦ (sqrt_le_sqrt (inSome_le μ (fun i ↦ E i j))).trans
    (sum_sqrt_larger fun _ ↦ measureReal_nonneg)) ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ ↦ h i

end
end
end PolynomialVisits.Blocks
