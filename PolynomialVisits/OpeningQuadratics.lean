module

public import PolynomialVisits.OpeningLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two neighboring integer translates of X²+1 -/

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

open Relative
def neighbor (i : Bool) : ℤ := if i then 1 else 0
abbrev keepBoth := AddMonoidHom.id (Bool → ℤ)

theorem translated_false : atShift quadratic neighbor false = quadratic := by
  simp [atShift,neighbor]

theorem translated_true : atShift quadratic neighbor true = (X+1)^2+1 := by
  simp [atShift,neighbor,taylor_apply,quadratic]

theorem shifted_coprime : RelativelyPrime (repeated quadratic) neighbor := by
  have he : IsCoprime ((atShift quadratic neighbor false).map (Int.castRingHom ℚ))
      ((atShift quadratic neighbor true).map (Int.castRingHom ℚ)) := by
    rw [translated_false,translated_true]
    simp only [quadratic,Polynomial.map_add,Polynomial.map_one,Polynomial.map_pow,
      Polynomial.map_X,map_one]
    refine ⟨C (1/5:ℚ)*(2*X+3),C (1/5:ℚ)*(1-2*X),?_⟩
    have hh : C (1/5:ℚ) * (5:ℚ[X]) = 1 := by
      rw [show (5:ℚ[X]) = C 5 by exact (map_ofNat (C : ℚ →+* ℚ[X]) 5).symm,←C_mul]
      norm_num
    linear_combination hh
  intro i j h
  cases i <;> cases j
  · exact False.elim (h rfl)
  · exact he
  · exact he.symm
  exact False.elim (h rfl)

theorem read_false (x : ℝ) (j n : ℕ) :
    readPair quadratic neighbor x j n false = (above x j (n^2+1):ℤ) := by
  rw [readPair,largeCount,translated_false,quadratic_eq]

theorem read_true (x : ℝ) (j n : ℕ) :
    readPair quadratic neighbor x j n true = (above x j ((n+1)^2+1):ℤ) := by
  have he : sizeValue (atShift quadratic neighbor true) n = (n+1)^2+1 := by
    rw [translated_true]
    simp [sizeValue]
    rw [show ((n:ℤ)+1)^2+1 = (((n+1)^2+1:ℕ):ℤ) by push_cast;rfl]
    exact Int.natAbs_natCast _
  rw [readPair,largeCount,he]

theorem unit_slopes :
    multiplicity (repeated quadratic) = (fun _ ↦ 1) := by
  ext i
  simp [multiplicity,repeated,one_factor]

theorem plane_profile (j : ℕ) :
    normalProfile keepBoth (multiplicity (repeated quadratic)) j (fun _ ↦ j) = 1/(2*π) := by
  rw [unit_slopes]
  have hv : diffusion keepBoth (fun _ ↦ 1) = 1 := by
    ext a b
    cases a <;> cases b <;>
      norm_num [diffusion,keepBoth,stepAt,Matrix.one_apply,Pi.single_apply,Fintype.sum_bool]
  have hz : modelOffset keepBoth (fun _ ↦ 1) j (fun _ ↦ j) = 0 := by
    ext a
    cases a <;> simp [modelOffset,toRealVec,realImage,keepBoth,stepAt,Pi.single_apply]
  rw [normalProfile,hz,hv,gaussValue,Fintype.card_bool,sq_sqrt (by positivity)]
  simp

theorem line_profile (j : ℕ) :
    normalProfile (subtractAt false true) (multiplicity (repeated quadratic)) j 0 =
      1/(2*√π) := by
  rw [unit_slopes,collision_profile (by decide : false ≠ true) (b := 1) rfl rfl,mul_one]

def equalCounts (x : ℝ) (j : ℕ) :=
  average (dyad x) fun n ↦ flag (above x j (n^2+1) = above x j ((n+1)^2+1))

def equalCenters (x : ℝ) (j : ℕ) :=
  average (dyad x) fun n ↦ flag (above x j (n^2+1) = j ∧ above x j ((n+1)^2+1) = j)

theorem read_center (x : ℝ) (j n : ℕ) :
    keepBoth (readPair quadratic neighbor x j n) = (fun _ ↦ (j:ℤ)) ↔
      above x j (n^2+1) = j ∧ above x j ((n+1)^2+1) = j := by
  change readPair quadratic neighbor x j n = _ ↔ _
  rw [funext_iff]
  constructor
  · intro h
    exact ⟨by simpa [read_false] using h false,by simpa [read_true] using h true⟩
  rintro ⟨hf,ht⟩ i
  cases i
  · rw [read_false,hf]
  rw [read_true,ht]

theorem opening : ∃ Q R : ℝ, ∀ᶠ x : ℝ in atTop,
    ∑ j ∈ indices x, 1/√(j:ℝ) * |√(j:ℝ) * equalCounts x j - 1/(2*√π)|^2 ≤ Q ∧
    ∑ j ∈ indices x, 1/(j:ℝ) * |(j:ℝ) * equalCenters x j - 1/(2*π)|^2 ≤ R := by
  obtain ⟨Q,hQ⟩ := pair_law regular_quadratic shifted_coprime
    (subtract_onto (by decide : false ≠ true)) (by simp)
  obtain ⟨R,hR⟩ := pair_law regular_quadratic shifted_coprime (φ := keepBoth)
    (fun z ↦ ⟨z,rfl⟩) (by simp)
  refine ⟨Q,R,?_⟩
  filter_upwards [hQ,hR] with x h₁ h₂
  constructor
  · simpa only [Fintype.card_unit,pow_one,equalCounts,subtract_zero,read_false,
      read_true,Int.natCast_inj,line_profile] using h₁ (fun _ ↦ 0)
  simpa only [Fintype.card_bool,sq_sqrt (Nat.cast_nonneg _),equalCenters,read_center,
    plane_profile] using h₂ (fun j _ ↦ j)

end Signs

end
end
end PolynomialVisits
