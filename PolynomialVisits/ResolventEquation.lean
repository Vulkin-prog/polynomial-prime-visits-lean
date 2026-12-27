module

public import PolynomialVisits.ResolventIntegral
public import PolynomialVisits.RecordLaplace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Solving the record equation by an ordinary matrix inverse -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology
variable {ι : Type*} [Fintype ι] {D : ι → ι → ℝ}
    {h : ι → ℝ → ℝ} {H u s t z : ℝ} {c v x : ι → ℝ}
variable (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hh : Probe h H)
variable [DecidableEq ι] (hd : NonnegForm D) (hz : z ≤ 0)

def stepMatrix (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (z u : ℝ) :=
  1 - z • weighted D (fun a ↦ u * h a u)

def response (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (z : ℝ) (a : ι) (u : ℝ) :=
  ((stepMatrix D h z u)⁻¹).mulVec 1 a

include hd hh hz in
theorem step_unit (hu : u ∈ Set.Ioo (0:ℝ) 1) : IsUnit (stepMatrix D h z u) :=
  weighted_unit hd (fun a ↦ mul_nonneg hu.1.le (hh.range a u (Set.Ioo_subset_Icc_self hu)).1) hz

include hd hz in
theorem reading_eq (a : ι) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    reading hh (boxInverse D H z) a u = response D h z a u := by
  have he := at_inverse hd hz (hh.input u)
  simp_rw [hh.input_val _ hu] at he
  rw [response,stepMatrix,← he]
  simp [reading,Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,atBox]

theorem step_eval (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ) (z u : ℝ) (a : ι) :
    (stepMatrix D h z u).mulVec (fun b ↦ L b u) a = L a u - z * advance D h L a u := by
  rw [stepMatrix,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,weighted_apply,advance]
  congr 2
  exact sum_congr rfl fun b _ ↦ by unfold follow; ring

include hd hh hz in
theorem response_equation (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    (stepMatrix D h z u).mulVec (fun b ↦ response D h z b u) = 1 := by
  rw [show (fun b ↦ response D h z b u) = ((stepMatrix D h z u)⁻¹).mulVec 1 from rfl,
    Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (step_unit hh hd hz hu)),Matrix.one_mulVec]

include hd hh hz in
theorem response_resolves : Resolves D h z (response D h z) := by
  intro a u hu
  have he := congrFun (response_equation hh hd hz hu) a
  rw [step_eval,Pi.one_apply] at he
  exact sub_eq_iff_eq_add.mp he

include hd hh hz in
theorem response_unique {L : ι → ℝ → ℝ} (hl : Resolves D h z L) (a : ι)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) : L a u = response D h z a u := by
  have he : (stepMatrix D h z u).mulVec (fun b ↦ L b u) = 1 := by
    ext b
    rw [step_eval,hl b u hu,add_sub_cancel_right]
    rfl
  exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr (step_unit hh hd hz hu)
    (he.trans (response_equation hh hd hz hu).symm)) a

include hd hz in
theorem reading_resolves : Resolves D h z (reading hh (boxInverse D H z)) := by
  intro a u hu
  rw [reading_eq hh hd hz a hu,response_resolves hh hd hz a u hu]
  simp only [advance,follow,reading_eq hh hd hz _ hu]

end Occupation

end
end
end PolynomialVisits
