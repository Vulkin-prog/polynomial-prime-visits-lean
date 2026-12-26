module

public import PolynomialVisits.LocalDefect
public import PolynomialVisits.RepeatedHits
public import PolynomialVisits.Glue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recover a full lattice level from a truncated level and a bounded displacement -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {m : ι → Bool} {Y : ℕ → ℝ}

variable {A H₀ D₀ F J G : ℝ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hf : RateError P B F) (hd : Carrier P s d)
    (ha : 0 ≤ A) (hr : log d ≤ A*L)
    (hz : 3/2 ≤ cutAt (exp L) M) (hu : u₀ ≤ 2*t^2)
    (h₀ : onset ι C A B F ≤ t) (hφ : Lifts φ l) (ht : t ≤ M)
    (h₁ : sieveThreshold C (σ/2000) ≤ u₀) (h₂ : u₀ ≤ sieveParam L M)
    (hg : (64*C*(8*B+12))^2 ≤ u₀)
    (hT : band L M u₀ ⊆ observed L M B)

def shiftBox (ι : Type*) [Fintype ι] [DecidableEq ι] (x : ℝ) :=
  Fintype.piFinset (fun _ : ι ↦ Icc (-(⌊x⌋₊:ℤ)) (⌊x⌋₊:ℤ))

theorem mem_shiftBox {w : ι → ℤ} (hw : ∀ i, ((w i).natAbs:ℝ) ≤ x) :
    w ∈ shiftBox ι x := by
  refine Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr ?_
  have hi := Nat.le_floor (hw i)
  omega

theorem shiftBox_card (ι : Type*) [Fintype ι] [DecidableEq ι] (hx : 0 ≤ x) :
    ((shiftBox ι x).card:ℝ) ≤ (2*x+1)^Fintype.card ι := by
  have he : (↑⌊x⌋₊ + 1 - -(↑⌊x⌋₊:ℤ)).toNat = 2*⌊x⌋₊+1 := by omega
  simp only [shiftBox,Fintype.card_piFinset,Int.card_Icc,he,prod_const,
    card_univ,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hx]) _

omit [DecidableEq κ] [Fintype κ] [Fintype ι] [DecidableEq ι] in
theorem level_split (φ : (ι → ℤ) →+ (κ → ℤ)) (L t : ℝ) (m : ι → Bool)
    (h : T ⊆ W) (a : W → ι → ℕ) :
    level φ L t m a = level φ L t m (project h a) +
      φ (cutSum L t (score m) (project (show W \ T ⊆ W from sdiff_subset) a)) := by
  unfold level cutSum
  rw [split_sum h,map_add]
  rfl

theorem short_shift (L t : ℝ) (m : ι → Bool)
    (a : W → ι → ℕ) (ha : height a ≤ x) :
    cutSum L t (score m) a ∈ shiftBox ι x := by
  apply mem_shiftBox
  intro i
  rw [cutSum,Finset.sum_apply]
  refine le_trans (Nat.cast_le.mpr (Int.natAbs_sum_le _ _)) ?_
  rw [Nat.cast_sum]
  refine le_trans (sum_le_sum fun p _ ↦ ?_) ha
  split
  · simp only [score, Int.natAbs_natCast]
    exact Nat.cast_le.mpr ((count_le _ _).trans (le_high _ _))
  simp

theorem gap_shift (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool)
    (z : ℕ × ListSpace ι W) (h : discrepancy P s z ≤ x) :
    gap P s L t (score m) z ∈ shiftBox ι x := by
  apply mem_shiftBox
  intro i
  refine le_trans ?_ ((gap_le P s L t m z).trans h)
  exact Nat.cast_le.mpr (single_le_sum (f := fun i ↦ (gap P s L t (score m) z i).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ i))

theorem shift_union {Ω : Type*} {μ : Ω → ℝ} (hμ : Weight μ) (hx : 0 ≤ x)
    {Y : Ω → Prop} (Z : (ι → ℤ) → Ω → Prop) {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hy : ∀ a, Y a → ∃ j ∈ shiftBox ι x, Z j a)
    (hz : ∀ j, w * prob μ (Z j) ≤ r) :
    w * prob μ Y ≤ (2*x+1)^Fintype.card ι * r := by
  refine le_trans (mul_le_mul_of_nonneg_left
    ((hμ.mono hy).trans (hμ.finite_union _ Z)) hw) ?_
  rw [mul_sum]
  exact (sum_le_sum (fun j _ ↦ hz j)).trans (by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (shiftBox_card ι hx) hr)

end
end
end PolynomialVisits.Valuations
