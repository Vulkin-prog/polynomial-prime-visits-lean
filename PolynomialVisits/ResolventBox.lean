module

public import PolynomialVisits.ResolventForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analytic inversion uniformly over the entire box of admissible weights -/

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

abbrev WeightBox (ι : Type*) (H : ℝ) := ι → Set.Icc (0:ℝ) H
abbrev BoxMat (ι : Type*) (H : ℝ) := Matrix ι ι C(WeightBox ι H,ℝ)

def weights (D : ι → ι → ℝ) (H : ℝ) : BoxMat ι H :=
  Matrix.of fun a b ↦ ⟨fun y ↦ D a b * (y b : ℝ),
    continuous_const.mul (continuous_apply b).subtypeVal⟩

def atBox (y : WeightBox ι H) := (ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom

variable [DecidableEq ι]

def pencil (D : ι → ι → ℝ) (H z : ℝ) : BoxMat ι H := 1 - z • weights D H

theorem at_pencil (D : ι → ι → ℝ) (y : WeightBox ι H) (z : ℝ) :
    (atBox y).mapMatrix (pencil D H z) = 1 - z • weighted D (fun a ↦ y a) := by
  rw [pencil,map_sub,map_one]
  rfl

theorem pencil_unit (hd : NonnegForm D) (hz : z ≤ 0) (H : ℝ) :
    IsUnit (pencil D H z) := by
  rw [Matrix.isUnit_iff_isUnit_det,ContinuousMap.isUnit_iff_forall_isUnit]
  intro y
  change IsUnit (atBox y (pencil D H z).det)
  rw [RingHom.map_det,at_pencil,← Matrix.isUnit_iff_isUnit_det]
  exact weighted_unit hd (fun a ↦ (y a).2.1) hz

def boxInverse (D : ι → ι → ℝ) (H z : ℝ) := Ring.inverse (pencil D H z)

theorem at_inverse (hd : NonnegForm D) (hz : z ≤ 0) (y : WeightBox ι H) :
    (atBox y).mapMatrix (boxInverse D H z) = (1 - z • weighted D (fun a ↦ y a))⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_left_inv
  rw [← at_pencil D y,← map_mul,boxInverse,Ring.inverse_mul_cancel _ (pencil_unit hd hz H),map_one]

/-- In the Banach algebra of matrices of continuous functions, the inverse varies
analytically with the scalar even when some of the weights vanish. -/
theorem inverse_analytic (hd : NonnegForm D) (H : ℝ) :
    AnalyticOnNhd ℝ (boxInverse D H) (Set.Iio 0) := by
  have ha : AnalyticOnNhd ℝ (Ring.inverse : BoxMat ι H → _) {x | IsUnit x} :=
    @analyticOnNhd_inverse ℝ _ _ _ _
      (@instHasSummableGeomSeriesOfCompleteSpace _ _ (inferInstance : CompleteSpace (BoxMat ι H)))
  intro z hz
  have hp : AnalyticAt ℝ (pencil D H) z :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  exact (ha _ (pencil_unit hd (show z < 0 from hz).le H)).comp hp

end Occupation

end
end
end PolynomialVisits
