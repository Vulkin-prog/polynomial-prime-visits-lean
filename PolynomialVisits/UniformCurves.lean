module

public import PolynomialVisits.ModelCurves
public import PolynomialVisits.MomentComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformity in the rounding and the choice of a coupled model -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
universe u

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    {V : Matrix κ κ ℝ} {m : κ → ℝ} {K C R D ε H : ℝ} {A : Finset ℝ}
    {p : ι → ℝ → κ → ℝ} {h : ι → ℝ → ℝ}

structure CurveTrial (m : κ → ℝ) (V : Matrix κ κ ℝ) (K C R : ℝ)
    (A : Finset ℝ) (p : ι → ℝ → κ → ℝ) where
  horizon : ℕ
  carrier : Type u
  [space : MeasurableSpace carrier]
  law : Measure carrier
  [prob : IsProbabilityMeasure law]
  path : ℕ → carrier → κ → ℤ
  level : ι → ℕ → κ → ℤ
  walk : GaussianWalk law horizon path m V K C
  follows : ∀ a, Follows A m (p a) R (level a) horizon

attribute [local instance] CurveTrial.space CurveTrial.prob

theorem uniform_curve_moment [Fintype ι] (hd : Fintype.card κ = 2)
    (m : κ → ℝ) (hv : V.PosDef) (K C R D : ℝ) (hA : Powers A) (p : ι → ℝ → κ → ℝ)
    (hh : Probe h H) (q : ℕ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ {S : Type u} [MeasurableSpace S]
      {ν : Measure S} [IsProbabilityMeasure ν] {Y : ℕ → S → κ → ℤ} {k : ι → ℕ → κ → ℤ},
      GaussianWalk ν T Y m V K C → (∀ a, Follows A m (p a) R (k a) T) → ∀ {x : ℝ},
      visitMass (Fintype.card κ) T ^ saving q 1 *
        |x - (∫ z, combinedRatio (Fintype.card κ) Y k (readout h T) T z ^ q ∂ν)| ≤ D →
      |x - center V ^ q * recordMoment (shapes V p) (overlap A p) h q| < ε := by
  let S' := CurveTrial.{u} m V K C R A p
  let T : S' → ℕ := CurveTrial.horizon
  have ht : Tendsto T (comap T atTop) atTop := tendsto_comap
  have h' := curve_ratio (Ω := fun z : S' ↦ z.carrier)
    (μ := fun z ↦ z.law) (Y := fun z ↦ z.path) (k := fun z ↦ z.level)
    (K := K) (C := C) (R := R) (m := m) (p := p) hd hv hA hh ht
    (Eventually.of_forall fun z ↦ z.walk) (Eventually.of_forall fun z ↦ z.follows) q
  have hl := (tendsto_iff_norm_sub_tendsto_zero.mp h').eventually
    (gt_mem_nhds (half_pos hε))
  have hu := ((tendsto_rpow_atTop (saving_pos q (by norm_num : 0 < 1))).comp
    (mass_top (Or.inr hd))).atTop_mul_const (half_pos hε)
  filter_upwards [eventually_comap.mp hl,hu.eventually (eventually_gt_atTop D)] with t he hc
  intro S _ ν _ Y k hw hb x hx
  let y := (∫ z, combinedRatio (Fintype.card κ) Y k (readout h t) t z ^ q ∂ν)
  have he' : ‖y - center V ^ q * recordMoment (shapes V p) (overlap A p) h q‖ < ε / 2 :=
    he ⟨t,S,ν,Y,k,hw,hb⟩ rfl
  have hxy : |x - y| < ε/2 := lt_of_mul_lt_mul_left (hx.trans_lt hc)
    (Real.rpow_nonneg (visitMass_nonneg ..) _)
  rw [Real.norm_eq_abs] at he'
  exact (abs_sub_le x y _).trans_lt (by linarith)

end Occupation

end
end
end PolynomialVisits
