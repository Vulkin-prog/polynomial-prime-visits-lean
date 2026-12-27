module

public import PolynomialVisits.VisitWeight
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Successive positive gaps and ordered observation times -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
variable {q T : ℕ} {t g : Fin q → ℕ}

/-- The time just before a specified observation, with initial value zero. -/
def prior {E : Type*} [Zero E] (x : Fin q → E) (i : Fin q) : E :=
  if _ : i.val = 0 then 0 else x ⟨i.val-1, by omega⟩

@[simp] theorem prior_zero {E : Type*} [Zero E] (x : Fin (q+1) → E) :
    prior x 0 = 0 := by simp [prior]

@[simp] theorem prior_succ {E : Type*} [Zero E] (x : Fin (q+1) → E) (i : Fin q) :
    prior x i.succ = x i.castSucc := by
  simp [prior]
  rfl

def arrival (g : Fin q → ℕ) (i : Fin q) := ∑ k ∈ Iic i, g k

def gaps (t : Fin q → ℕ) (i : Fin q) := t i - prior t i

theorem prior_arrival (g : Fin q → ℕ) (i : Fin q) :
    prior (arrival g) i = ∑ k ∈ Iio i, g k := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    induction i using Fin.cases with
    | zero =>
      have he : Iio (0 : Fin (q+1)) = ∅ := by ext k; simp
      simp [he]
    | succ i =>
      have he : Iio i.succ = Iic i.castSucc := by
        ext k
        simp only [mem_Iio,mem_Iic,Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc]
        omega
      rw [prior_succ,he,arrival]

theorem arrival_add (g : Fin q → ℕ) (i : Fin q) :
    prior (arrival g) i + g i = arrival g i := by
  rw [prior_arrival,arrival]
  exact sum_Iio_add_eq_sum_Iic _

@[simp] theorem gaps_arrival (g : Fin q → ℕ) : gaps (arrival g) = g := by
  funext i
  change arrival g i - prior (arrival g) i = g i
  exact Nat.sub_eq_of_eq_add (by rw [add_comm,arrival_add])

theorem before_le (ht : StrictMono t) {i j : Fin q} (h : i < j) : t i ≤ prior t j := by
  rw [prior,dite_eq_right (by omega)]
  exact ht.monotone (by simp only [Fin.le_def]; omega)

theorem prior_lt (ht : StrictMono t) (hp : ∀ i, 0 < t i) (i : Fin q) :
    prior t i < t i := by
  unfold prior
  split
  · exact hp i
  · exact ht (by simp only [Fin.lt_def]; omega)

theorem arrival_gaps (ht : StrictMono t) (hp : ∀ i, 0 < t i) : arrival (gaps t) = t := by
  funext i
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    induction i using Fin.induction with
    | zero =>
      rw [← arrival_add,prior_zero,gaps,prior_zero,Nat.sub_zero,zero_add]
    | succ i ih =>
      rw [← arrival_add,prior_succ,ih,gaps,prior_succ]
      exact Nat.add_sub_of_le (ht Fin.castSucc_lt_succ).le

theorem arrival_strict (hg : ∀ i, 0 < g i) : StrictMono (arrival g) := by
  intro i j hij
  have he : arrival g i ≤ prior (arrival g) j := by
    rw [arrival,prior_arrival]
    exact sum_le_sum_of_subset fun k hk ↦ mem_Iio.mpr ((mem_Iic.mp hk).trans_lt hij)
  exact he.trans_lt (by have := arrival_add g j; have := hg j; omega)

theorem arrival_le (g : Fin q → ℕ) (i : Fin q) : arrival g i ≤ ∑ j, g j :=
  sum_le_sum_of_subset (subset_univ _)

theorem sum_gap_le (ht : StrictMono t) (hp : ∀ i, 0 < t i) (hb : ∀ i, t i ≤ T) :
    ∑ j, gaps t j ≤ T := by
  cases q with
  | zero => simp
  | succ q =>
    have he : Iic (Fin.last q) = univ := by ext i; simp [Fin.le_last]
    have hh := congrFun (arrival_gaps ht hp) (Fin.last q)
    rw [arrival,he] at hh
    exact hh.le.trans (hb _)

def tuples (q : ℕ) (s : Finset ℕ) : Finset (Fin q → ℕ) := Fintype.piFinset fun _ ↦ s

theorem mem_tuples {s : Finset ℕ} : t ∈ tuples q s ↔ ∀ i, t i ∈ s := Fintype.mem_piFinset

def ordered (q T : ℕ) := (tuples q (Icc 1 T)).filter StrictMono

def simplex (q T : ℕ) := (tuples q (Icc 1 T)).filter (fun g ↦ ∑ i, g i ≤ T)

theorem mem_ordered :
    t ∈ ordered q T ↔ (∀ i, 0 < t i ∧ t i ≤ T) ∧ StrictMono t := by
  simp only [ordered,mem_filter,mem_tuples,mem_Icc]
  rfl

theorem mem_simplex :
    g ∈ simplex q T ↔ (∀ i, 0 < g i) ∧ ∑ i, g i ≤ T := by
  rw [simplex,mem_filter,mem_tuples]
  constructor
  · exact fun ⟨h,h'⟩ ↦ ⟨fun i ↦ (mem_Icc.mp (h i)).1,h'⟩
  rintro ⟨h,h'⟩
  exact ⟨fun i ↦ mem_Icc.mpr ⟨h i,(single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _)
    (mem_univ i)).trans h'⟩,h'⟩

theorem gaps_mem (ht : t ∈ ordered q T) : gaps t ∈ simplex q T := by
  obtain ⟨h,hh⟩ := mem_ordered.mp ht
  exact mem_simplex.mpr ⟨fun i ↦ Nat.sub_pos_of_lt (prior_lt hh (fun j ↦ (h j).1) i),
    sum_gap_le hh (fun j ↦ (h j).1) (fun j ↦ (h j).2)⟩

theorem arrival_mem (hg : g ∈ simplex q T) : arrival g ∈ ordered q T := by
  obtain ⟨h,hh⟩ := mem_simplex.mp hg
  refine mem_ordered.mpr ⟨fun i ↦ ⟨?_,(arrival_le g i).trans hh⟩,arrival_strict h⟩
  rw [← arrival_add]
  exact Nat.add_pos_right _ (h i)

theorem ordered_as_gaps {R : Type*} [AddCommMonoid R] (q T : ℕ) (f : (Fin q → ℕ) → R) :
    ∑ t ∈ ordered q T, f t = ∑ g ∈ simplex q T, f (arrival g) := by
  have he (t : Fin q → ℕ) (ht : t ∈ ordered q T) : arrival (gaps t) = t :=
    arrival_gaps (mem_ordered.mp ht).2 fun i ↦ ((mem_ordered.mp ht).1 i).1
  exact sum_bij' (fun t _ ↦ gaps t) (fun g _ ↦ arrival g) (fun _ ↦ gaps_mem)
    (fun _ ↦ arrival_mem) he (fun g _ ↦ gaps_arrival g) (fun t ht ↦ by rw [he t ht])

end Occupation

end
end
end PolynomialVisits
