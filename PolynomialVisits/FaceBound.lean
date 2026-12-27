module

public import PolynomialVisits.IntegerEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A discrete summation-by-parts estimate for one face of a box -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Matching
open Matrix
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {k x y : κ → ℤ} {S : Finset (κ → ℤ)} {a b d D : ℝ}
variable {f : (κ → ℤ) → ℝ} {w q : ℝ} {u : κ → ℤ} {r : (κ → ℤ) → ℝ}

def face (S : Finset (κ → ℤ)) (u : κ → ℤ) := S.filter fun k ↦ k-u ∉ S

omit [DecidableEq κ] in
theorem translate_sum (S : Finset (κ → ℤ)) (u : κ → ℤ) (f : (κ → ℤ) → ℝ) :
    ∑ k ∈ S with k-u ∈ S, f k = ∑ k ∈ S with k+u ∈ S, f (k+u) := by
  refine sum_bij' (fun k _ ↦ k-u) (fun k _ ↦ k+u) ?_ ?_ ?_ ?_ ?_
  · intro k h
    obtain ⟨hk,hu⟩ := mem_filter.mp h
    simp [hk,hu]
  · intro k h
    obtain ⟨hk,hu⟩ := mem_filter.mp h
    simp [hk,hu]
  all_goals intros; simp

omit [DecidableEq κ] in
theorem face_bound (hw : 0 < w) (hq : 0 ≤ q)
    (hf : ∀ k ∈ S, 0 ≤ f k)
    (hr : ∀ k ∈ S, 1 ≤ r k ∧ r k ≤ w)
    (h₁ : ∀ k ∈ S, k-u ∉ S → r k = w)
    (h₂ : ∀ k ∈ S, k+u ∉ S → r k = 1)
    (h₃ : ∀ k ∈ S, k+u ∈ S → r (k+u) = r k-1)
    (hg : ∀ k ∈ S, k+u ∈ S → f k-f (k+u) ≤ q * (f k + f (k+u))) :
    ∑ k ∈ face S u, f k ≤ (w⁻¹ + 2*q) * ∑ k ∈ S, f k := by
  let B := S.filter (fun k ↦ k+u ∈ S)
  let A := S.filter (fun k ↦ k-u ∈ S)
  have he : w * ∑ k ∈ face S u, f k = (∑ k ∈ S, f k) +
      ∑ k ∈ B, (r k-1) * (f k-f (k+u)) := by
    have hh := sum_filter_add_sum_filter_not (s := S) (fun k ↦ k-u ∈ S) (fun k ↦ r k * f k)
    rw [translate_sum S u (fun k ↦ r k * f k)] at hh
    have h₀ : ∑ k ∈ face S u, r k*f k = w * ∑ k ∈ face S u, f k := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk ↦ by
        rw [h₁ k (mem_filter.mp hk).1 (mem_filter.mp hk).2]
    have h₄ : ∑ k ∈ S, r k*f k = (∑ k ∈ S, f k) + ∑ k ∈ B, (r k-1)*f k := by
      rw [show ∑ k ∈ B, (r k-1)*f k = ∑ k ∈ S, (r k-1)*f k from
        sum_subset (filter_subset _ _) (fun k hk hn ↦ by
          rw [h₂ k hk (fun hm ↦ hn (mem_filter.mpr ⟨hk,hm⟩))]; ring),←sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    have h₅ : ∑ k ∈ B, r (k+u)*f (k+u) = ∑ k ∈ B, (r k-1)*f (k+u) := by
      exact sum_congr rfl fun k hk ↦ by
        rw [h₃ k (mem_filter.mp hk).1 (mem_filter.mp hk).2]
    change (∑ k ∈ B, r (k+u)*f (k+u)) + (∑ k ∈ face S u, r k*f k) = _ at hh
    rw [h₅,h₀,h₄] at hh
    simp only [mul_sub,sum_sub_distrib]
    linarith
  have hh : ∑ k ∈ B, (r k-1) * (f k-f (k+u)) ≤
      w*q * ((∑ k ∈ S, f k) + ∑ k ∈ S, f k) := by
    refine le_trans (b := ∑ k ∈ B, w * (q * (f k + f (k+u)))) ?_ ?_
    · refine sum_le_sum fun k hk ↦ ?_
      obtain ⟨h,h'⟩ := mem_filter.mp hk
      refine le_trans (mul_le_mul_of_nonneg_left (hg k h h') (sub_nonneg.mpr (hr k h).1)) ?_
      exact mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans (hr k h).2)
        (mul_nonneg hq (add_nonneg (hf k h) (hf _ h')))
    rw [←mul_sum,←mul_sum,sum_add_distrib,←mul_assoc]
    have ht (T : Finset (κ → ℤ)) (h : T ⊆ S) : ∑ k ∈ T, f k ≤ ∑ k ∈ S, f k :=
      sum_le_sum_of_subset_of_nonneg h fun k hk _ ↦ hf k hk
    exact mul_le_mul_of_nonneg_left (add_le_add (ht B (filter_subset _ _))
      ((translate_sum S u f).symm.le.trans (ht A (filter_subset _ _)))) (by positivity)
  apply le_of_mul_le_mul_left _ hw
  rw [he]
  refine (add_le_add le_rfl hh).trans (le_of_eq ?_)
  field_simp
  ring

def latticeBox (lo hi : κ → ℤ) := Fintype.piFinset fun i ↦ Icc (lo i) (hi i)

def thickness (lo hi : κ → ℤ) (i : κ) : ℝ := hi i - (lo i:ℝ) + 1

variable {lo hi : κ → ℤ}

theorem mem_latticeBox : k ∈ latticeBox lo hi ↔ ∀ i, lo i ≤ k i ∧ k i ≤ hi i := by
  simp only [latticeBox,Fintype.mem_piFinset,mem_Icc]

omit [DecidableEq κ] [Fintype κ] in
theorem thickness_pos (h : lo ≤ hi) (i : κ) : 0 < thickness lo hi i :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast h i)) one_pos

theorem upper_move (hx : x ∈ latticeBox lo hi) (i : κ) :
    x + stepAt i ∈ latticeBox lo hi ↔ x i < hi i := by
  have hm := mem_latticeBox.mp hx
  have ha := hm i
  constructor
  · intro h
    have := mem_latticeBox.mp h i
    simp [stepAt] at this
    omega
  · intro h
    refine mem_latticeBox.mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      simp [stepAt]
      omega
    simpa [stepAt,Pi.single_eq_of_ne hj] using hm j

theorem lower_move (hx : x ∈ latticeBox lo hi) (i : κ) :
    x - stepAt i ∈ latticeBox lo hi ↔ lo i < x i := by
  have hm := mem_latticeBox.mp hx
  have ha := hm i
  constructor
  · intro h
    have := mem_latticeBox.mp h i
    simp [stepAt] at this
    omega
  · intro h
    refine mem_latticeBox.mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      simp [stepAt]
      omega
    simpa [stepAt,Pi.single_eq_of_ne hj] using hm j

theorem lower_face (h : lo ≤ hi) (hq : 0 ≤ q)
    (hf : ∀ k ∈ latticeBox lo hi, 0 ≤ f k) (i : κ)
    (hg : ∀ k ∈ latticeBox lo hi, k+stepAt i ∈ latticeBox lo hi →
      f k-f (k+stepAt i) ≤ q * (f k + f (k+stepAt i))) :
    ∑ k ∈ face (latticeBox lo hi) (stepAt i), f k ≤
      ((thickness lo hi i)⁻¹ + 2*q) * ∑ k ∈ latticeBox lo hi, f k := by
  refine face_bound (r := fun k ↦ hi i - (k i:ℝ) + 1) (thickness_pos h i) hq hf
    (fun k hk ↦ ?_) (fun k hk hn ↦ ?_) (fun k hk hn ↦ ?_) (fun k _ _ ↦ ?_) hg
  · unfold thickness
    have ha : (lo i:ℝ) ≤ k i ∧ (k i:ℝ) ≤ hi i := by exact_mod_cast mem_latticeBox.mp hk i
    constructor <;> linarith
  · rw [lower_move hk] at hn
    rw [show k i = lo i from le_antisymm (not_lt.mp hn) (mem_latticeBox.mp hk i).1]
    rfl
  · rw [upper_move hk] at hn
    rw [show k i = hi i from le_antisymm (mem_latticeBox.mp hk i).2 (not_lt.mp hn)]
    ring
  · simp [stepAt]; ring

theorem upper_face (h : lo ≤ hi) (hq : 0 ≤ q)
    (hf : ∀ k ∈ latticeBox lo hi, 0 ≤ f k) (i : κ)
    (hg : ∀ k ∈ latticeBox lo hi, k-stepAt i ∈ latticeBox lo hi →
      f k-f (k-stepAt i) ≤ q * (f k + f (k-stepAt i))) :
    ∑ k ∈ face (latticeBox lo hi) (-stepAt i), f k ≤
      ((thickness lo hi i)⁻¹ + 2*q) * ∑ k ∈ latticeBox lo hi, f k := by
  refine face_bound (r := fun k ↦ (k i:ℝ) - lo i + 1) (thickness_pos h i) hq hf
    (fun k hk ↦ ?_) (fun k hk hn ↦ ?_) (fun k hk hn ↦ ?_) (fun k _ _ ↦ ?_) ?_
  · unfold thickness
    have ha : (lo i:ℝ) ≤ k i ∧ (k i:ℝ) ≤ hi i := by exact_mod_cast mem_latticeBox.mp hk i
    constructor <;> linarith
  · rw [sub_neg_eq_add,upper_move hk] at hn
    rw [show k i = hi i from le_antisymm (mem_latticeBox.mp hk i).2 (not_lt.mp hn)]
    rfl
  · rw [←sub_eq_add_neg,lower_move hk] at hn
    rw [show k i = lo i from le_antisymm (not_lt.mp hn) (mem_latticeBox.mp hk i).1]
    ring
  · simp [stepAt]; ring
  · simpa only [sub_eq_add_neg] using hg

theorem edge_is_faced (hf : ∀ k ∈ S, 0 ≤ f k) :
    ∑ k ∈ edge S, f k ≤ ∑ i : κ, ((∑ k ∈ face S (stepAt i), f k) +
      (∑ k ∈ face S (-stepAt i), f k)) := by
  simp only [edge,face,sum_filter,sub_neg_eq_add,←sum_add_distrib]
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun k hk ↦ ?_
  have hp := hf k hk
  let g (i : κ) :=
    (if k-stepAt i ∉ S then f k else 0) + (if k+stepAt i ∉ S then f k else 0)
  have hg (i : κ) (_ : i ∈ (univ : Finset κ)) : 0 ≤ g i :=
    add_nonneg (ite_nonneg hp le_rfl) (ite_nonneg hp le_rfl)
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    refine le_trans ?_ (single_le_sum hg (mem_univ i))
    unfold g
    rcases hi with h|h
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_left (ite_nonneg hp le_rfl)
    rw [ite_eq_left h]
    exact le_add_of_nonneg_right (ite_nonneg hp le_rfl)
  exact sum_nonneg hg

def adjacent (x y : κ → ℤ) := ∃ i, y = x + stepAt i ∨ y = x - stepAt i

def sideRate (lo hi : κ → ℤ) := ∑ i, (thickness lo hi i)⁻¹

theorem box_edge (h : lo ≤ hi) (hq : 0 ≤ q)
    (hf : ∀ k ∈ latticeBox lo hi, 0 ≤ f k)
    (hg : ∀ k ∈ latticeBox lo hi, ∀ k' ∈ latticeBox lo hi, adjacent k k' →
      f k-f k' ≤ q * (f k + f k')) :
    ∑ k ∈ edge (latticeBox lo hi), f k ≤
      (2*sideRate lo hi + 4*Fintype.card κ*q) * ∑ k ∈ latticeBox lo hi, f k := by
  refine (edge_is_faced hf).trans ((sum_le_sum fun i _ ↦ add_le_add
    (lower_face h hq hf i fun k hk h' ↦ hg k hk _ h' ⟨i,.inl rfl⟩)
    (upper_face h hq hf i fun k hk h' ↦ hg k hk _ h' ⟨i,.inr rfl⟩)).trans
      (le_of_eq ?_))
  simp only [sum_add_distrib,←sum_mul,sum_const,card_univ,nsmul_eq_mul,sideRate]
  ring

end Matching

end
end
end PolynomialVisits
