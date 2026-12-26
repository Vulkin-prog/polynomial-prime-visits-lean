module

public import PolynomialVisits.FiniteInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Characteristic decay by extracting two equal masses -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Matrix
variable {Ω ι κ β : Type*} [Fintype κ]
  {Z : Ω → κ → ℤ} {W : Ω → ℝ} {S : Finset Ω} {c t R : ℝ} {y : κ → ℝ}

theorem adjacent_gain (x : ℝ) : ‖1 + wave x‖ ≤ 2 - (1-cos x)/2 := by
  have he : ‖1 + wave x‖^2 = 2+2*cos x := by
    rw [add_comm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,wave_norm,map_one,mul_one,wave_real]
    ring
  linarith [sq_nonneg (‖1 + wave x‖ - 2)]

theorem extract_pair {u v d : ℝ} (hd : 0 ≤ d) (hu : d ≤ u) (hv : d ≤ v) (x : ℝ) :
    ‖(u:ℂ) + (v:ℂ)*wave x‖ ≤ u + v - (d/2)*(1-cos x) := by
  have he : (u:ℂ) + v*wave x = (d:ℂ)*(1+wave x) +
      (((u-d:ℝ):ℂ) + ((v-d:ℝ):ℂ)*wave x) := by push_cast; ring
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hu),Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hv),wave_norm]
  linarith [mul_le_mul_of_nonneg_left (adjacent_gain x) hd]

theorem finite_trivial (hW : ∀ a ∈ S, 0 ≤ W a) (Z : Ω → κ → ℤ) (y : κ → ℝ) :
    ‖finiteTransform S W Z y‖ ≤ ∑ a ∈ S, W a := by
  refine (norm_sum_le ..).trans (sum_le_sum fun a ha ↦ ?_)
  rw [norm_mul,latticePhase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (hW a ha)]

theorem pair_decay (hW : ∀ a ∈ S, 0 ≤ W a) (hR : ∑ a ∈ S, W a ≤ R)
    {a b : Ω} (ha : a ∈ S) (hb : b ∈ S) (hab : b ≠ a)
    (hz : Z a = 0) (hd : 0 ≤ c) (hu : 2*c*R ≤ W a) (hv : 2*c*R ≤ W b)
    (y : κ → ℝ) :
    ‖finiteTransform S W Z y‖ ≤ R * exp (-(c * (1-cos (toRealVec (Z b) ⬝ᵥ y)))) := by
  have hr := (sum_nonneg hW).trans hR
  have hh : b ∈ S.erase a := mem_erase.mpr ⟨hab,hb⟩
  let T := (S.erase a).erase b
  have hw : ∀ x ∈ T, 0 ≤ W x := fun x h ↦ hW _ (mem_of_mem_erase (mem_of_mem_erase h))
  have he : finiteTransform S W Z y =
      ((W a:ℂ) + W b * latticePhase y (Z b)) + finiteTransform T W Z y := by
    unfold finiteTransform T
    rw [←add_sum_erase _ _ ha,←add_sum_erase _ _ hh,hz,latticePhase_zero,mul_one,add_assoc]
  have hs : W a + (W b + ∑ x ∈ T, W x) ≤ R := by
    unfold T
    rwa [add_sum_erase _ _ hh,add_sum_erase _ _ ha]
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add
    (extract_pair (by positivity) hu hv _) (finite_trivial hw Z y)).trans ?_)
  linarith [mul_le_mul_of_nonneg_left
    (add_one_le_exp (-(c*(1-cos (toRealVec (Z b) ⬝ᵥ y))))) hr]

end
end
end PolynomialVisits
