module

public import PolynomialVisits.RecordWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The overlap form as an integral of sums of squares -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {ι : Type*} [Fintype ι] {κ : Type*} {A : Finset ℝ} {D : ι → ι → ℝ}
    {h : ι → ℝ → ℝ} {H u s t z : ℝ} {v x : ι → ℝ}

def NonnegForm (D : ι → ι → ℝ) :=
  ∀ v : ι → ℝ, 0 ≤ ∑ a, v a * ∑ b, D a b * v b

theorem partition_form {β : Type*} (f : ι → β) (v : ι → ℝ) :
    0 ≤ ∑ a, ∑ b, if f b = f a then v a * v b else 0 := by
  let s := univ.image f
  have hm : ∀ a ∈ univ, f a ∈ s := fun a ha ↦ mem_image_of_mem f ha
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_nonneg fun c _ ↦ ?_
  have h : (∑ a ∈ univ.filter (fun a ↦ f a = c),
      ∑ b, if f b = f a then v a * v b else 0) = (∑ a ∈ univ.filter (fun a ↦ f a = c), v a)^2 := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [(mem_filter.mp ha).2,← sum_filter,mul_sum]
  rw [h]
  exact sq_nonneg _

omit [Fintype ι] in
theorem overlap_trans (A : Finset ℝ) (p : ι → ℝ → κ → ℝ) {a b d : ι}
    (hab : t < overlap A p a b) (hbd : t < overlap A p b d) : t < overlap A p a d := by
  unfold overlap at *
  have h := separation_triangle A (p d) (p a) (p b)
  rcases max_choice (separation A (p d) (p b)) (separation A (p b) (p a)) with he|he <;>
    rw [he] at h <;> linarith

omit [Fintype ι] in
theorem overlap_class (A : Finset ℝ) (p : ι → ℝ → κ → ℝ) (ht : t < 1) (a b : ι) :
    t < overlap A p a b ↔ (fun j ↦ t < overlap A p b j) = (fun j ↦ t < overlap A p a j) := by
  constructor
  · intro h
    funext j
    have h' : t < overlap A p b a := by rw [overlap,separation_swap]; exact h
    exact propext ⟨overlap_trans A p h,overlap_trans A p h'⟩
  · intro h
    have he := congrFun h b
    simpa [overlap,ht] using he.symm

def layer (D : ι → ι → ℝ) (v : ι → ℝ) (a b : ι) :=
  (Set.Ioo 0 (D a b)).indicator (fun _ ↦ v a * v b)

theorem layer_nonneg (A : Finset ℝ) (p : ι → ℝ → κ → ℝ) (v : ι → ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ ∑ a, ∑ b, layer (overlap A p) v a b t := by
  refine (partition_form (fun a j ↦ t < overlap A p a j) v).trans_eq ?_
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  simp only [layer,Set.indicator,Set.mem_Ioo,ht.1,true_and]
  rw [← overlap_class A p ht.2 a b]

omit [Fintype ι] in
theorem layer_integral (v : ι → ℝ) (a b : ι) (h : 0 ≤ D a b ∧ D a b ≤ 1) :
    (∫ t in Set.Ioo 0 1, layer D v a b t) = v a * (D a b * v b) := by
  have he : Set.Ioo (0:ℝ) (D a b) ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo le_rfl h.2
  rw [layer,setIntegral_indicator measurableSet_Ioo,Set.inter_eq_right.mpr he,
    setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left h.1,smul_eq_mul]
  ring

/-- At each height the superlevel sets are the classes of a partition. This also covers
repeated curves, where the resulting positive semidefinite form is singular. -/
theorem overlap_form (hA : Powers A) (p : ι → ℝ → κ → ℝ) : NonnegForm (overlap A p) := by
  intro v
  have hi (a b : ι) : IntegrableOn (layer (overlap A p) v a b) (Set.Ioo 0 1) :=
    (integrableOn_const (by simp : volume (Set.Ioo (0:ℝ) 1) ≠ ⊤)).indicator measurableSet_Ioo
  have he : 0 ≤ ∫ t in Set.Ioo (0:ℝ) 1, ∑ a, ∑ b, layer (overlap A p) v a b t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦ layer_nonneg A p v ht
  rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b)] at he
  refine he.trans_eq (sum_congr rfl fun a _ ↦ ?_)
  rw [integral_finsetSum _ (fun b _ ↦ hi a b),mul_sum]
  exact sum_congr rfl fun b _ ↦ layer_integral _ _ _ (overlap_bound hA p a b)

end Occupation

end
end
end PolynomialVisits
