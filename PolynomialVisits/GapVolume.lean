module

public import PolynomialVisits.LogMesh
public import PolynomialVisits.SquareMesh
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two limiting domains and their exact volumes -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {q d i j T : ℕ} {g : Fin q → ℕ} {x : Fin q → ℝ}
    {f : (Fin q → ℕ) → ℝ} {a : ℕ → ℝ → ℕ} {b c : ℕ → ℝ} {C : ℝ}

def roundRegion (q : ℕ) := {x : Fin q → ℝ | ∑ i, (x i)^2 < 1}

def content (d q : ℕ) : ℝ :=
  if d = 1 then √π ^ q / Real.Gamma ((q:ℝ)/2 + 1) else 1

def duration (d T : ℕ) : ℝ :=
  if d = 1 then √(T:ℝ) else logSpan T

theorem duration_pos (d : ℕ) (ht : 0 < T) : 0 < duration d T := by
  unfold duration
  split
  · positivity
  · exact span_pos ht

theorem duration_top (d : ℕ) : Tendsto (duration d) atTop atTop := by
  unfold duration
  by_cases hd : d = 1
  · simpa only [ite_eq_left hd,Function.comp_def] using
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  · simpa only [ite_eq_right hd] using span_limit

theorem content_pos (d q : ℕ) : 0 < content d q := by
  unfold content
  split
  · exact div_pos (by positivity) (Gamma_pos_of_pos (by positivity))
  · exact one_pos

@[simp] theorem content_zero (d : ℕ) : content d 0 = 1 := by simp [content]

@[simp] theorem content_one : content 1 1 = 2 := by
  rw [content,ite_eq_left rfl,pow_one,Nat.cast_one,Gamma_add_one (by norm_num),
    Gamma_one_half_eq]
  field_simp

@[simp] theorem content_two : content 1 2 = π := by
  rw [content,ite_eq_left rfl,sq_sqrt pi_pos.le]
  norm_num [Gamma_add_one,Gamma_one]

theorem roundVolume (q : ℕ) : volume.real (roundRegion q) = content 1 q := by
  have he : volume (roundRegion q) = ENNReal.ofReal (content 1 q) := by
    have hh := volume_sum_rpow_lt_one (Fin q) one_le_two
    rw [Fintype.card_fin,Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
      Gamma_one_half_eq,← mul_assoc,mul_div_cancel₀ _ two_ne_zero,one_mul] at hh
    simpa [roundRegion,content,sq_abs] using hh
  rw [measureReal_def,he,ENNReal.toReal_ofReal (content_pos ..).le]

theorem measurable_round (q : ℕ) : MeasurableSet (roundRegion q) :=
  measurableSet_lt (by fun_prop) measurable_const

theorem interiorVolume (q : ℕ) : volume.real (interior q) = content 2 q := by
  rw [measureReal_def,interior,volume_pi_pi]
  simp [Real.volume_Ioo,content]

theorem measurable_interior (q : ℕ) : MeasurableSet (interior q) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

theorem ae_coordinates (q : ℕ) : ∀ᵐ x : Fin q → ℝ ∂volume, ∀ i, x i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff,volume_pi]
  simp only [ne_eq,not_not]
  exact Measure.pi_eval_preimage_null (fun _ : Fin q ↦ (volume : Measure ℝ)) (i := i) (s := {0}) (measure_singleton (0:ℝ))

/-- The gap constraint becomes a Euclidean ball in dimension one and the full
open unit cube in dimension two. Both constructions include order zero. -/
structure Region (d q : ℕ) (a : ℕ → ℝ → ℕ) (c : ℕ → ℝ) (S : Set (Fin q → ℝ)) : Prop
    extends Mesh d a (duration d) c where
  meas_set : MeasurableSet S
  vol : volume.real S = content d q
  inside : ∀ ⦃x⦄, x ∈ S → ∀ᶠ T in atTop, a T ∘ x ∈ simplex q T
  outside : ∀ ⦃x⦄, x ∉ S → (∀ i, x i ≠ 0) → ∀ ⦃T⦄, 0 < T → a T ∘ x ∉ simplex q T
  diverge : ∀ ⦃x⦄, x ∈ S → (∀ i, x i ≠ 0) → ∀ i, Tendsto (fun T ↦ a T (x i)) atTop atTop

theorem square_region (q : ℕ) : Region 1 q squareGap squareFix (roundRegion q) where
  toMesh := square_mesh
  meas_set := measurable_round q
  vol := roundVolume q
  inside := fun _ h ↦ square_inside h
  outside := fun _ h _ _ _ ↦ square_outside (le_of_not_gt h)
  diverge := fun _ _ h i ↦ square_tendsto (h i)

theorem log_region (q : ℕ) : Region 2 q logGap logFix (interior q) where
  toMesh := log_mesh
  meas_set := measurable_interior q
  vol := interiorVolume q
  inside := fun _ ↦ log_inside
  outside := fun _ h hn _ ht ↦ log_outside h hn ht
  diverge := fun _ h _ i ↦ logGap_tendsto ((mem_interior.mp h i).1)

end Occupation

end
end
end PolynomialVisits
