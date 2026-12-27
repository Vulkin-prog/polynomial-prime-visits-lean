module

public import PolynomialVisits.ShortModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First visits to a deterministic tube and a terminal comparison -/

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

def tube (x R : ℝ) : Finset ℤ := Icc ⌈x-R⌉ ⌊x+R⌋

theorem mem_tube {x : ℝ} : b ∈ tube x R ↔ |(b:ℝ) - x| ≤ R := by
  rw [tube,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem tube_size (x : ℝ) (hr : 0 ≤ R) : ((tube x R).card:ℝ) ≤ 2*R+1 := by
  rw [tube, Int.card_Icc]
  by_cases h : 0 ≤ ⌊x+R⌋ + 1 - ⌈x-R⌉
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
    push_cast
    linarith [Int.floor_le (x+R),Int.le_ceil (x-R)]
  simp [Int.toNat_of_nonpos (not_le.mp h).le]
  linarith

def visit (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (R : ℝ) (i : ℕ) :=
  {z | |(X i z:ℝ) - k i| ≤ R}

def first (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (R : ℝ) (i : ℕ) :=
  {z | z ∈ visit X k R i ∧ ∀ j < i, z ∉ visit X k R j}

def anyVisit (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (R : ℝ) (n : ℕ) :=
  {z | ∃ i < n, z ∈ visit X k R i}

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem first_union (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (R : ℝ) (n : ℕ) :
    anyVisit X k R n = ⋃ i ∈ range n, first X k R i := by
  ext z
  simp only [anyVisit,first,Set.mem_ofPred_eq,Set.mem_iUnion,mem_range]
  constructor
  · rintro ⟨i,hi,he⟩
    have hh : ∃ j, z ∈ visit X k R j := ⟨i,he⟩
    exact ⟨Nat.find hh,lt_of_le_of_lt (Nat.find_min' hh he) hi,Nat.find_spec hh,
      fun _ h ↦ Nat.find_min hh h⟩
  rintro ⟨i,hi,he,_⟩
  exact ⟨i,hi,he⟩

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem first_disjoint {E : ℕ → Set Ω} (hf : ∀ i, E i ⊆ first X k R i) (S : Finset ℕ) :
    (↑S : Set ℕ).PairwiseDisjoint E := by
  intro i _ j _ hij
  refine Set.disjoint_left.mpr fun z hi hj ↦ ?_
  rcases hij.lt_or_gt with h|h
  · exact (hf j hj).2 i h (hf i hi).1
  exact (hf i hi).2 j h (hf j hj).1

variable (D : Model μ X T m C n)
include D

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Model.tube_bound (hi : i < n) (x : ℝ) (hr : 0 ≤ R) :
    √T * μ.real {z | |(X i z:ℝ) - x| ≤ R} ≤ (2*R+1)*C := by
  have he : {z | |(X i z:ℝ) - x| ≤ R} = ⋃ b ∈ tube x R, {z | X i z = b} := by
    ext z; simp [mem_tube]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (sqrt_nonneg T)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun b _ ↦ D.peak i hi b)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (tube_size x hr) D.nonneg

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Model.first_joint (h : i < j) (hj : j < n) (k : ℕ → ℤ) (R S : ℝ) :
    μ.real (first X k R i ∩ centered X m S i j) =
      μ.real (first X k R i) * μ.real (centered X m S i j) := by
  let E := {x : Fin (i+1) → ℤ | |(x ⟨i,by omega⟩:ℝ) - k i| ≤ R ∧
    ∀ a, ∀ h : a < i, ¬ |(x ⟨a,by omega⟩:ℝ) - k a| ≤ R}
  let U := {x : ℤ | |(x:ℝ)-((j:ℝ)-i)*m| ≤ S}
  exact (congrArg ENNReal.toReal ((D.indep i j h hj).measure_inter_preimage_eq_mul E U
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet)).trans ENNReal.toReal_mul

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Model.first_move (hk : Follows k n m A) (hi : i < j) (hj : j < n)
    (h : C ≤ (j:ℝ)-i) (R : ℝ) :
    μ.real (first X k R i) ≤ C * μ.real (first X k R i ∩ centered X m (2*√n) i j) ∧
    first X k R i ∩ centered X m (2*√n) i j ⊆
      {z | |(X j z:ℝ) - ((k 0:ℝ)+j*m)| ≤ R+(A+2)*√n} := by
  constructor
  · rw [D.first_joint hi hj,mul_left_comm]
    exact le_mul_of_one_le_right measureReal_nonneg (D.returns i j hi hj h)
  rintro z ⟨⟨hz,_⟩,hc⟩
  change |(X i z:ℝ) - k i| ≤ R at hz
  change |(((X j-X i) z : ℤ):ℝ) - ((j:ℝ)-i)*m| ≤ _ at hc
  rw [Pi.sub_apply,Int.cast_sub] at hc
  change |(X j z:ℝ) - ((k 0:ℝ)+j*m)| ≤ _
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hk i (hi.trans hj)),abs_le.mp hz,abs_le.mp hc]

end Short

end
end
end PolynomialVisits
