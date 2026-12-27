module

public import PolynomialVisits.RecordWeight
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting the last coordinate from the cube of log-gap heights -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q : ℕ} {ι : Type*} {x : Fin q → ℝ} {u t : ℝ}

def append (x : Fin q → ι) (u : ι) : Fin (q+1) → ι := Fin.snoc (α := fun _ ↦ ι) x u

@[simp] theorem append_last (x : Fin q → ι) (u : ι) :
    append x u (Fin.last q) = u := Fin.snoc_last (α := fun _ ↦ ι) _ _

@[simp] theorem append_cast (x : Fin q → ι) (u : ι) (i : Fin q) :
    append x u i.castSucc = x i := Fin.snoc_castSucc (α := fun _ ↦ ι) _ _ _

theorem append_forall (P : Fin (q+1) → Prop) :
    (∀ i, P i) ↔ P (Fin.last q) ∧ ∀ i : Fin q, P i.castSucc :=
  ⟨fun h ↦ ⟨h _,fun _ ↦ h _⟩,fun h ↦ Fin.lastCases h.1 h.2⟩

theorem append_sum [Fintype ι] (F : (Fin (q+1) → ι) → ℝ) :
    ∑ b, F b = ∑ a, ∑ b : Fin q → ι, F (append b a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (q+1) ↦ ι)) F,Fintype.sum_prod_type]
  rfl

def cube (q : ℕ) (t : ℝ) := Set.univ.pi fun _ : Fin q ↦ Set.Ioo 0 t

theorem mem_cube : x ∈ cube q t ↔ ∀ i, 0 < x i ∧ x i < t := by
  simp [cube,Set.mem_pi]

theorem cube_sub (ht : t ≤ 1) : cube q t ⊆ interior q := by
  intro x hx
  exact mem_interior.mpr fun i ↦
    ⟨(mem_cube.mp hx i).1,(mem_cube.mp hx i).2.trans_le ht⟩

theorem cube_meas (q : ℕ) (t : ℝ) : MeasurableSet (cube q t) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

theorem cube_finite (q : ℕ) (t : ℝ) : volume (cube q t) < ⊤ := by
  rw [cube,volume_pi_pi]
  simp [Real.volume_Ioo]

theorem cube_vol (q : ℕ) (ht : 0 ≤ t) : volume.real (cube q t) = t^q := by
  rw [measureReal_def,cube,volume_pi_pi]
  simp [Real.volume_Ioo,ht]

theorem append_mem : append x u ∈ cube (q+1) t ↔ u ∈ Set.Ioo 0 t ∧ x ∈ cube q t := by
  rw [mem_cube,append_forall,mem_cube]
  simp

def splitHeight (q : ℕ) : (Fin (q+1) → ℝ) ≃ᵐ ℝ × (Fin q → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last q)

theorem split_symm (u : ℝ) (x : Fin q → ℝ) : (splitHeight q).symm (u,x) = append x u := by
  rw [splitHeight,MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp [Fin.insertNthEquiv,append]

theorem cube_split (q : ℕ) (t : ℝ) : MeasurePreserving (splitHeight q).symm
    ((volume.prod volume).restrict (Set.Ioo 0 t ×ˢ cube q t))
    (volume.restrict (cube (q+1) t)) := by
  have he : (splitHeight q).symm ⁻¹' (cube (q+1) t) = Set.Ioo 0 t ×ˢ cube q t := by
    ext ⟨u,x⟩
    rw [Set.mem_preimage,split_symm,append_mem]
    rfl
  rw [← he]
  exact ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) (Fin.last q)).symm).restrict_preimage
    (cube_meas _ _)

theorem cube_integral {F : (Fin (q+1) → ℝ) → ℝ} (hf : IntegrableOn F (cube (q+1) t)) :
    (∫ x in cube (q+1) t, F x) = ∫ u in Set.Ioo 0 t, ∫ x in cube q t, F (append x u) := by
  have hh := ((cube_split q t).integrable_comp_emb (splitHeight q).symm.measurableEmbedding).mpr hf
  rw [← (cube_split q t).integral_comp' F,setIntegral_prod (fun z ↦ F ((splitHeight q).symm z)) hh]
  simp only [split_symm]

theorem cube_integral_rev {F : (Fin (q+1) → ℝ) → ℝ} (hf : IntegrableOn F (cube (q+1) t)) :
    (∫ x in cube (q+1) t, F x) = ∫ x in cube q t, ∫ u in Set.Ioo 0 t, F (append x u) := by
  have hh := ((cube_split q t).integrable_comp_emb (splitHeight q).symm.measurableEmbedding).mpr hf
  rw [← Measure.prod_restrict] at hh
  rw [← (cube_split q t).integral_comp' F,← Measure.prod_restrict,
    integral_prod_symm (fun z ↦ F ((splitHeight q).symm z)) hh]
  simp only [split_symm]

theorem cube_mono {s : ℝ} (h : s ≤ t) : cube q s ⊆ cube q t :=
  fun _ hx ↦ mem_cube.mpr fun i ↦ ⟨(mem_cube.mp hx i).1,(mem_cube.mp hx i).2.trans_le h⟩

theorem cube_summit (hx : x ∈ cube q t) (i : Fin q) : 0 < summit x i ∧ summit x i < t := by
  obtain ⟨j,_,hj⟩ := summit_at x i
  rw [hj]
  exact mem_cube.mp hx j

theorem summit_top {x : Fin (q+1) → ℝ} (i : Fin (q+1)) :
    x i ≤ summit x (Fin.last q) := le_summit x (Fin.le_last _)

end Occupation

end
end
end PolynomialVisits
