module

public import PolynomialVisits.AveragedSigns
public import PolynomialVisits.InitialWindow
public import PolynomialVisits.BlockLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The projection onto the difference of two counts -/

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
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a c : ι} {r : ι → ℝ}

def subtractAt (a c : ι) : (ι → ℤ) →+ (Unit → ℤ) where
  toFun x _ := x a-x c
  map_zero' := by ext;simp
  map_add' x y := by ext;simp;ring

omit [Fintype ι] [DecidableEq ι] in
theorem subtract_zero (a c : ι) (x : ι → ℤ) : subtractAt a c x = 0 ↔ x a = x c := by
  constructor
  · intro h
    exact sub_eq_zero.mp (congrFun h ())
  exact fun h ↦ funext fun _ ↦ sub_eq_zero.mpr h

omit [Fintype ι] in
theorem subtract_onto (h : a ≠ c) : Function.Surjective (subtractAt a c) := by
  intro y
  refine ⟨Pi.single a (y ()),funext fun ⟨⟩ ↦ ?_⟩
  simp [subtractAt,Pi.single_eq_of_ne h.symm]

theorem subtract_drift (a c : ι) (r : ι → ℝ) :
    realImage (subtractAt a c) r () = r a - r c := by
  simp [realImage,subtractAt,stepAt,Pi.single_apply,mul_ite,mul_sub,sum_sub_distrib]

theorem subtract_variance (h : a ≠ c) (r : ι → ℝ) :
    (diffusion (subtractAt a c) r).det = r a + r c := by
  rw [Matrix.det_unique]
  have he (i : ι) : r i * ((subtractAt a c (stepAt i) ():ℤ):ℝ) *
      ((subtractAt a c (stepAt i) ():ℤ):ℝ) =
      (if a = i then r i else 0) + (if c = i then r i else 0) := by
    by_cases ha : a = i
    · subst i; simp [subtractAt,stepAt,h.symm]
    by_cases hc : c = i
    · subst i; simp [subtractAt,stepAt,h]
    simp [subtractAt,stepAt,ha,hc]
  simp only [diffusion,Matrix.of_apply]
  simp_rw [he,sum_add_distrib]
  simp

theorem collision_profile (h : a ≠ c) (ha : r a = b) (hc : r c = b) (t : ℝ) :
    normalProfile (subtractAt a c) r t 0 = 1/(2*√(π*b)) := by
  have he : realImage (subtractAt a c) r = 0 := by
    funext ⟨⟩
    rw [subtract_drift,ha,hc,sub_self];rfl
  have hh : modelOffset (subtractAt a c) r t 0 = 0 := by ext;simp [modelOffset,he,toRealVec]
  rw [normalProfile,hh,gaussValue,subtract_variance h,ha,hc,Fintype.card_unit,pow_one,
    ←sqrt_mul (by positivity),show 2*π*(b+b) = 2^2*(π*b) by ring,
    sqrt_mul (by positivity),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  simp

end Signs

end
end
end PolynomialVisits
