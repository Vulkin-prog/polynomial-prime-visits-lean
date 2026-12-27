module

public import PolynomialVisits.SameValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two fixed translates on one integer interval -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open Blocks
variable {a : Bool → ℤ}

def offsets (a : Bool → ℤ) (x : ℝ) (i : Bool) :=
  shiftsAt x () + a i

def repeated (P : ℤ[X]) (_ : Bool) := P
def atShift (P : ℤ[X]) (a : Bool → ℤ) (i : Bool) := taylor (a i) P

theorem repeated_family (h : Regular P) : Family (repeated P) :=
  ⟨fun _ ↦ h.1,fun _ ↦ h.2⟩

theorem shift_eval (P : ℤ[X]) (a : Bool → ℤ) (x : ℝ) (n : ℕ) (i : Bool) :
    value (repeated P) (offsets a x) n i =
      (atShift P a i).eval (origin x n:ℤ) := by
  rw [atShift,taylor_eval]
  simp [value,repeated,offsets,shiftsAt,origin,add_assoc]

theorem pair_coprime (ha : RelativelyPrime (repeated P) a) (x : ℝ) :
    RelativelyPrime (repeated P) (offsets a x) := by
  intro i j h
  have hh := (ha h).map (taylorAlgHom ((shiftsAt x ():ℤ):ℚ)).toRingHom
  simp only [translated,offsets,map_taylor,map_add,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,taylorAlgHom_apply,taylor_taylor] at hh ⊢
  exact hh

theorem offset_bound (a : Bool → ℤ) :
    ∀ᶠ x : ℝ in atTop, ShiftBound (offsets a x) 2 (log x) := by
  have he : ∀ᶠ x : ℝ in atTop, ∀ i, |(a i:ℝ)|+1 ≤ x :=
    eventually_all.mpr fun _ ↦ eventually_ge_atTop _
  filter_upwards [he,eventually_ge_atTop (4:ℝ)] with x hx h
  intro i
  rw [offsets,Int.cast_add,shiftsAt,Int.cast_add,Int.cast_natCast,Int.cast_one,
    two_mul,exp_add,exp_log (by linarith : 0 < x)]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (⌊x⌋₊:ℝ)+1)]
  nlinarith [hx i,Nat.floor_le (show 0 ≤ x by linarith)]

theorem shifted_setting (hP : Regular P) (ha : RelativelyPrime (repeated P) a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℝ in atTop,
    Setting (repeated P) (offsets a x) 0 (dyad x).card 2 (1/2) B (log x) (lastTime x) ∧
    conditioned (repeated P) (offsets a x) (dyad x).card (frozen (log x) (lastTime x)) 0 =
      range (dyad x).card ∧
    (∀ i, ∀ n ∈ dyad x, (sizeValue (atShift P a i) n:ℝ) ≤ exp (log x * B)) ∧
    ∀ i, ∀ n ∈ dyad x, (atShift P a i).eval (n:ℤ) ≠ 0 := by
  choose D hD hd using fun i ↦ dyad_bound (atShift P a i)
  let B := max (D false) (D true)
  have he (i) : D i ≤ B := by cases i;exact le_max_left ..;exact le_max_right ..
  have ho : ∀ᶠ x : ℝ in atTop, ∀ i, ∀ n ∈ dyad x, (atShift P a i).eval (n:ℤ) ≠ 0 := by
    refine eventually_all.mpr fun i ↦ eventual_value (fun h ↦ hP.ne (taylor_injective (a i) ?_))
    exact h.trans (map_zero _).symm
  refine ⟨B,(hD false).trans (he false),?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_all.mpr hd,ho,offset_bound a]
    with x hx hv hn hu
  have hx' : 1 < x := by linarith
  have hh (i) (n) (h : n ∈ dyad x) : (sizeValue (atShift P a i) n:ℝ) ≤ exp (log x*B) :=
    (hv i n h).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (he i) (log_pos hx').le))
  have hg (n : ℕ) (h : n ∈ range (dyad x).card) : Good (repeated P) (offsets a x) n := by
    intro i
    rw [shift_eval]
    exact hn i _ (in_interval h)
  have hc : conditioned (repeated P) (offsets a x) (dyad x).card (frozen (log x) (lastTime x)) 0 =
      range (dyad x).card := by
    simp [last_empty hx',conditioned,sample,filter_true_of_mem hg]
  refine ⟨⟨hu,pair_coprime ha x,interval_size hx,?_,(last_cut hx').ge,?_,?_⟩,hc,hh,hn⟩
  · rw [hc]
    intro n h
    refine ⟨hg n h,fun i ↦ ?_⟩
    rw [shift_eval]
    exact hh i _ (in_interval h)
  · rw [last_empty hx']
    simp only [Valuations.cost,prod_empty,Nat.cast_one]
    exact one_le_exp_iff.mpr (by have := log_pos hx'; positivity)
  simp [last_empty hx']

end Signs

end
end
end PolynomialVisits
