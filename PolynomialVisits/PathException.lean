module

public import PolynomialVisits.SelectedComplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discarding exceptional paths only at the tested level -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

variable {E : Set Ω} {F : Ω → ℂ} {W : Ω → ℤ} {P K : ℝ} (hf : ∀ z, ‖F z‖ ≤ 1)

def Rare (μ : Measure Ω) (X : ℕ → Ω → ℤ) (E : Set Ω) (T K : ℝ) (n : ℕ) :=
  ∀ i, i < n → ∀ x : ℤ, √(T+i)*μ.real {z | X i z = x ∧ z ∈ E} ≤ K*rate n

include hf in
theorem agree (U V : Ω → ℤ) (x : ℤ) (he : ∀ z, z ∈ E → V z = X i z)
    (hu : ∀ z, z ∉ E → U z = V z) :
    ‖weightedLaw μ F U x - weightedLaw μ F V x‖ ≤
      μ.real {z | U z = x ∧ z ∈ E} + μ.real {z | X i z = x ∧ z ∈ E} := by
  have hh (A : Set Ω) := (unit_test (μ := μ) hf).int.indicator (Set.to_countable A).measurableSet
  have eq : weightedLaw μ F U x - weightedLaw μ F V x =
      (∫ z, {z | U z = x ∧ z ∈ E}.indicator F z ∂μ) -
      ∫ z, {z | X i z = x ∧ z ∈ E}.indicator F z ∂μ := by
    rw [weightedLaw,weightedLaw,←integral_sub (hh _) (hh _),←integral_sub (hh _) (hh _)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ E
    · simp [Set.indicator,hz,he z hz]
    simp [Set.indicator,hz,hu z hz]
    split <;> simp_all
  rw [eq]
  exact (norm_sub_le ..).trans (add_le_add
    ((unit_test hf).mass_cut (Set.to_countable _).measurableSet)
    ((unit_test hf).mass_cut (Set.to_countable _).measurableSet))

include hf in
theorem agreement (hx : Rare μ X E T K n) (hy : Rare μ Y E T K n)
    (he : ∀ z, z ∈ E → W z = 0)
    (hu : ∀ z, z ∉ E → ∀ i, i < n → Y i z = X i z - W z) (k : ℕ → ℤ) :
    Close T n (line μ F Y k) (line μ F (displaced X W) k) (2*K) := by
  unfold Close
  have hh (i : ℕ) (hi : i ∈ range n) :
      √(T+i)*‖line μ F Y k i - line μ F (displaced X W) k i‖ ≤ K*rate n + K*rate n := by
    have h := mem_range.mp hi
    have hv (z) (hz : z ∈ E) : displaced X W i z = X i z := by simp [displaced,he z hz]
    refine (mul_le_mul_of_nonneg_left (agree hf (Y i) _ (k i) hv
      (fun z hz ↦ hu z hz i h)) (sqrt_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (hy i h _) (hx i h _)
  exact (sum_le_sum hh).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul];ring)

structure Link (μ : Measure Ω) (X Y : ℕ → Ω → ℤ) (T K P : ℝ) (n : ℕ) where
  bad : Set Ω
  shift : Ω → ℤ
  bound : ∀ z, |(shift z:ℝ)| ≤ 2^depth P n
  drop : ∀ z, z ∈ bad → shift z = 0
  follows : ∀ z, z ∉ bad → ∀ i, i < n → Y i z = X i z - shift z
  model : Rare μ X bad T K n
  integers : Rare μ Y bad T K n

def transferPrice (C A P K : ℝ) := 2*K + 2*selectionPrice C A P

variable (D : Regular μ X T m C n) (Q : Link μ X Y T K P n)
  (hp : 1 ≤ P) (hk : Follows k n m A) (ha : 0 ≤ A)

include hf D Q hp hk ha in
theorem Regular.transfer :
    Close T n (line μ F Y k) (line μ F X k) (transferPrice C A P K) :=
  (agreement hf Q.model Q.integers Q.drop Q.follows k).add
    (D.complex_select hf hp Q.bound hk ha)

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem Follows.translated (hk : Follows k n m A) (b : ℤ) :
    Follows (fun i ↦ k i+b) n m A := by
  intro i hi
  simpa only [Int.cast_add,add_sub_add_right_eq_sub] using hk i hi

def translationPrice (C A P K : ℝ) :=
  transferPrice C A P K + (2*selectionPrice C A P + transferPrice C A P K)

include hf D Q hp hk ha in
theorem Regular.translation (hb : |(b:ℝ)| ≤ 2^depth P n) :
    Close T n (line μ F Y k) (line μ F Y (fun i ↦ k i+b)) (translationPrice C A P K) := by
  have hh := D.complex_select hf hp (W := fun _ ↦ b) (fun _ ↦ hb) hk ha
  have he : line μ F (displaced X (fun _ ↦ b)) k = line μ F X (fun i ↦ k i+b) := by
    funext i
    simp [line,weightedLaw,displaced,sub_eq_iff_eq_add]
  rw [he] at hh
  exact (D.transfer hf Q hp hk ha).add (hh.symm.add
    (D.transfer hf Q hp (hk.translated b) ha).symm)

end Short

end
end
end PolynomialVisits
