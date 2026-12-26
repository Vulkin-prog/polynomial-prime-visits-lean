module

public import PolynomialVisits.ShiftMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lifting a box through a surjective lattice map -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {t : ι → ℝ≥0} {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {j H B : ℝ} {k w : κ → ℤ} {n : ℕ}

def Lifts (φ : (ι → ℤ) →+ (κ → ℤ)) (l : κ → ι → ℤ) := ∀ b, φ (l b) = Pi.single b 1

omit [Fintype ι] [Fintype κ] in
theorem lifts_of_surjective (h : Function.Surjective φ) : ∃ l, Lifts φ l :=
  Classical.axiomOfChoice fun b ↦ h (Pi.single b 1)

def liftVector (l : κ → ι → ℤ) (y : κ → ℤ) := ∑ b, y b • l b

def liftSize (l : κ → ι → ℤ) := ∑ b, length₁ (l b)

omit [Fintype ι] in
theorem Lifts.map (h : Lifts φ l) (y : κ → ℤ) : φ (liftVector l y) = y := by
  rw [liftVector,map_sum]
  funext b
  rw [Finset.sum_apply,sum_eq_single b]
  · rw [map_zsmul,h b,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  · intro a _ ha
    rw [map_zsmul,h a,Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm ha),smul_zero]
  · simp

omit [DecidableEq κ] in
theorem liftVector_bound (l : κ → ι → ℤ) (y : κ → ℤ) (i : ι) :
    |liftVector l y i| ≤ ∑ b, |y b| * (length₁ (l b):ℤ) := by
  rw [liftVector,Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (single_le_sum (f := fun a ↦ ((l b) a).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ i))

def shiftCube (κ : Type*) [Fintype κ] [DecidableEq κ] (n : ℕ) :=
  Fintype.piFinset (fun _ : κ ↦ Icc (0:ℤ) n)

theorem shiftCube_size (κ : Type*) [Fintype κ] [DecidableEq κ] (n : ℕ) :
    (shiftCube κ n).card = (n+1)^Fintype.card κ := by
  simp [shiftCube,Fintype.card_piFinset,Int.card_Icc]

theorem liftVector_cube (l : κ → ι → ℤ) (hy : w ∈ shiftCube κ n) (i : ι) :
    |liftVector l w i| ≤ ((n * liftSize l : ℕ):ℤ) := by
  have hh (b) := mem_Icc.mp (Fintype.mem_piFinset.mp hy b)
  refine (liftVector_bound l w i).trans ?_
  unfold liftSize
  rw [Nat.cast_mul,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [abs_of_nonneg (hh b).1]
  exact (hh b).2

omit [Fintype ι] in
theorem Lifts.disjoint_fibers (h : Lifts φ l) (k : κ → ℤ) :
    Function.Injective (fun z : (φ ⁻¹' {k}) × (κ → ℤ) ↦ z.1.val + liftVector l z.2) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  change x.val + liftVector l u = y.val + liftVector l v at he
  have hh := congrArg φ he
  rw [map_add,map_add,h.map,h.map, show φ x.val = k from x.property,
    show φ y.val = k from y.property] at hh
  have := add_left_cancel hh
  subst v
  exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl

end
end
end PolynomialVisits
