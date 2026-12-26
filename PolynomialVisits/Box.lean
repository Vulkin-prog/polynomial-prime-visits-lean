module

public import PolynomialVisits.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The central box in the integer lattice -/

namespace PolynomialVisits
open Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {ι : Type*}

def countsOf (x : ι → ℤ) := fun a ↦ (x a).toNat

/-- Zero extension from the nonnegative lattice. -/
def extendCounts {A : Type*} [Zero A] (f : (ι → ℕ) → A) (x : ι → ℤ) : A := by
  classical
  exact if ∀ a, 0 ≤ x a then f (countsOf x) else 0

theorem extendCounts_eq {A : Type*} [Zero A] (f : (ι → ℕ) → A)
    {x : ι → ℤ} (hx : ∀ a, 0 ≤ x a) : extendCounts f x = f (countsOf x) := by
  simp [extendCounts, hx]

variable [Fintype ι] {t : ι → ℝ≥0} {R : ℝ} {w : ι → ℤ}

theorem coord_le_length (w : ι → ℤ) (a : ι) : |(w a : ℝ)| ≤ (length₁ w : ℝ) := by
  have he : |w a| ≤ (length₁ w : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (single_le_sum (f := fun b ↦ (w b).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ a))
  exact_mod_cast he

omit [Fintype ι] in
theorem band_of_close {x : ι → ℤ} (h : ∀ a, |(x a : ℝ) - t a| ≤ 2 * R)
    (ht : ∀ a, 4 * R ≤ (t a : ℝ)) :
    (∀ a, 0 ≤ x a) ∧ InBand t (countsOf x) := by
  have hp (a) : 0 ≤ x a := by
    have hu := (abs_le.mp (h a)).1
    have he : 0 ≤ (x a : ℝ) := by linarith [ht a, (t a).coe_nonneg]
    exact_mod_cast he
  refine ⟨hp, fun a ↦ ?_⟩
  have he : (countsOf x a : ℝ) = x a := by
    exact_mod_cast Int.toNat_of_nonneg (hp a)
  rw [he]
  obtain ⟨hh, hh'⟩ := abs_le.mp (h a)
  constructor <;> linarith [ht a, (t a).coe_nonneg]

variable [DecidableEq ι]

def box (t : ι → ℝ≥0) (R : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun a ↦ Icc ⌈(t a : ℝ)-R⌉ ⌊(t a : ℝ)+R⌋)

theorem mem_box {x : ι → ℤ} : x ∈ box t R ↔ ∀ a, |(x a : ℝ) - t a| ≤ R := by
  simp only [box, Fintype.mem_piFinset, mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  exact forall_congr' fun a ↦ by constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem box_band (hR : 0 ≤ R) (ht : ∀ a, 4 * R ≤ (t a : ℝ))
    {x : ι → ℤ} (hx : x ∈ box t R) :
    (∀ a, 0 ≤ x a) ∧ InBand t (countsOf x) :=
  band_of_close (fun a ↦ (mem_box.mp hx a).trans (by linarith)) ht

theorem shifted_band (hw : (length₁ w : ℝ) ≤ R) (ht : ∀ a, 4 * R ≤ (t a : ℝ))
    {x : ι → ℤ} (hx : x ∈ box t R) :
    (∀ a, 0 ≤ (x-w) a) ∧ InBand t (countsOf (x-w)) := by
  apply band_of_close _ ht
  intro a
  obtain ⟨_, _⟩ := abs_le.mp (mem_box.mp hx a)
  obtain ⟨_, _⟩ := abs_le.mp ((coord_le_length w a).trans hw)
  rw [Pi.sub_apply, Int.cast_sub, abs_le]
  constructor <;> linarith

theorem box_inj (hR : 0 ≤ R) (ht : ∀ a, 4 * R ≤ (t a : ℝ)) :
    Set.InjOn (countsOf (ι := ι)) (box t R : Set (ι → ℤ)) := by
  intro x hx y hy he
  funext a
  have hh := congrFun he a
  rw [← Int.toNat_of_nonneg ((box_band hR ht hx).1 a),
    ← Int.toNat_of_nonneg ((box_band hR ht hy).1 a)]
  exact congrArg Nat.cast hh

theorem box_displacement (hw : (length₁ w : ℝ) ≤ R) (ht : ∀ a, 4 * R ≤ (t a : ℝ)) :
    displacement (box t R) countsOf (fun x ↦ countsOf (x-w)) (-w) := by
  intro x hx a
  have hh := (box_band ((Nat.cast_nonneg _).trans hw) ht hx).1 a
  have he := (shifted_band hw ht hx).1 a
  unfold countsOf
  rw [Int.toNat_of_nonneg hh, Int.toNat_of_nonneg he, Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg]

end
end
end PolynomialVisits
