module

public import PolynomialVisits.FirstHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The probability of meeting a tube on the short window -/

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

def watchPrice (C A B : ℝ) :=
  C*((2*(B+(A+2))+1)*C) + (C+1)*((2*B+1)*C)

theorem watchPrice_nonneg {B : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ watchPrice C A B := by unfold watchPrice; positivity

theorem late_size (C : ℝ) (hc : 0 ≤ C) (n : ℕ) :
    (((range n).filter (fun i : ℕ ↦ ¬ C ≤ ((n-1:ℕ):ℝ)-i)).card:ℝ) ≤ C+1 := by
  let S := (range n).filter (fun i : ℕ ↦ ¬ C ≤ ((n-1:ℕ):ℝ)-i)
  have he : S.image (fun i ↦ n-1-i) ⊆ range ⌈C⌉₊ := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨h,hh⟩ := mem_filter.mp hi
    rw [mem_range] at h ⊢
    rw [←Nat.cast_lt (α := ℝ),Nat.cast_sub (by omega : i ≤ n-1)]
    exact lt_of_lt_of_le (not_le.mp hh) (Nat.le_ceil _)
  have hh : Set.InjOn (fun i ↦ n-1-i) S := by
    intro i hi j hj hij
    change n-1-i = n-1-j at hij
    have h := mem_range.mp (mem_filter.mp hi).1
    have h' := mem_range.mp (mem_filter.mp hj).1
    omega
  have hh' := card_le_card he
  rw [card_image_of_injOn hh,card_range] at hh'
  exact (Nat.cast_le.mpr hh').trans (Nat.ceil_lt_add_one hc).le

variable (D : Model μ X T m C n) {B : ℝ}
include D

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Model.tube_sqrt (hi : i < n) (x : ℝ) (hr : 0 ≤ R) (hR : R ≤ B*√n) :
    √T * μ.real {z | |(X i z:ℝ) - x| ≤ R} ≤ ((2*B+1)*C)*√n := by
  have hn := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr D.length)
  refine (D.tube_bound hi x hr).trans ?_
  rw [mul_right_comm _ C]
  exact mul_le_mul_of_nonneg_right (by linarith) D.nonneg

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem Model.late {k : ℕ → ℤ} (hr : 0 ≤ R) (hR : R ≤ B*√n) (hb : 0 ≤ B) :
    √T * (∑ i ∈ (range n).filter (fun i : ℕ ↦ ¬ C ≤ ((n-1:ℕ):ℝ)-i),
      μ.real (first X k R i)) ≤ (C+1)*((2*B+1)*C)*√n := by
  rw [mul_sum]
  have hc := D.nonneg
  refine (sum_le_sum (g := fun _ ↦ ((2*B+1)*C)*√n) fun i hi ↦ ?_).trans ?_
  · have hh : first X k R i ⊆ visit X k R i := fun _ h ↦ h.1
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hh) (sqrt_nonneg _)).trans
      (D.tube_sqrt (mem_range.mp (mem_filter.mp hi).1) (k i) hr hR)
  rw [sum_const,nsmul_eq_mul,mul_assoc (C+1)]
  exact mul_le_mul_of_nonneg_right (late_size C hc n) (by positivity)

theorem Model.early (hk : Follows k n m A) (ha : 0 ≤ A) (hr : 0 ≤ R) (hR : R ≤ B*√n) :
    √T * (∑ i ∈ (range n).filter (fun i : ℕ ↦ C ≤ ((n-1:ℕ):ℝ)-i),
      μ.real (first X k R i)) ≤ C*((2*(B+(A+2))+1)*C)*√n := by
  let j := n-1
  let W := (range n).filter (fun i : ℕ ↦ C ≤ (j:ℝ)-i)
  let E (i : ℕ) := first X k R i ∩ centered X m (2*√n) i j
  let U := {z | |(X j z:ℝ) - ((k 0:ℝ)+j*m)| ≤ R+(A+2)*√n}
  have hj : j < n := Nat.sub_lt D.length Nat.one_pos
  have move (i : ℕ) (hi : i ∈ W) :
      μ.real (first X k R i) ≤ C * μ.real (E i) ∧ E i ⊆ U := by
    have hh := (mem_filter.mp hi).2
    have hij : (i:ℝ) < j := by linarith [D.cost]
    exact D.first_move hk (Nat.cast_lt.mp hij) hj hh R
  have he : (⋃ i ∈ W, E i) ⊆ U := Set.iUnion₂_subset fun i hi ↦ (move i hi).2
  have hb : ∑ i ∈ W, μ.real (E i) ≤ μ.real U := by
    rw [←measureReal_biUnion_finset
      (first_disjoint (X := X) (k := k) (R := R) (E := E) (fun _ ↦ Set.inter_subset_left) W)
      (fun i _ ↦ (Set.to_countable _).measurableSet)]
    exact measureReal_mono he
  have hh := sum_le_sum (s := W) fun i hi ↦ (move i hi).1
  rw [←mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hb D.nonneg))
    (sqrt_nonneg T)).trans ?_
  rw [mul_left_comm,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (D.tube_sqrt hj _ (by positivity)
    (show R+(A+2)*√n ≤ (B+(A+2))*√n by linarith)) D.nonneg

theorem Model.any_visit (hk : Follows k n m A) (ha : 0 ≤ A)
    (hr : 0 ≤ R) (hR : R ≤ B*√n) (hb : 0 ≤ B) :
    √T * μ.real (anyVisit X k R n) ≤ watchPrice C A B * √n := by
  rw [first_union,measureReal_biUnion_finset (first_disjoint (fun _ ↦ Set.Subset.rfl) _)
    (fun _ _ ↦ (Set.to_countable _).measurableSet),
    ←sum_filter_add_sum_filter_not (p := fun i : ℕ ↦ C ≤ ((n-1:ℕ):ℝ)-i),mul_add,
    watchPrice,add_mul]
  exact add_le_add (D.early hk ha hr hR) (D.late hr hR hb)

end Short

end
end
end PolynomialVisits
