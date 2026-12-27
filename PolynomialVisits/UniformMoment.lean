module

public import PolynomialVisits.UniformExcess
public import PolynomialVisits.MomentComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform moment limits including the comparison error -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
universe u

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Matrix κ κ ℝ} {m : κ → ℝ} {K C R D ε : ℝ}

attribute [local instance] Trial.space Trial.prob

theorem uniform_moment (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (m : κ → ℝ) (V : Matrix κ κ ℝ) (K C R D : ℝ) (q : ℕ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ {S : Type u} [MeasurableSpace S]
      {ν : Measure S} [IsProbabilityMeasure ν] {Y : ℕ → S → κ → ℤ} {b : ℕ → κ → ℤ},
      GaussianWalk ν T Y m V K C → Central m R b T → ∀ {x : ℝ},
      visitMass (Fintype.card κ) T ^ saving q 1 *
        |x - (∫ z, ratio (Fintype.card κ) Y b T z ^ q ∂ν)| ≤ D →
      |x - returnMoment (Fintype.card κ) (center V) q| < ε := by
  let A := Trial.{u} m V K C R
  let T : A → ℕ := Trial.horizon
  let d := Fintype.card κ
  have ht : Tendsto T (comap T atTop) atTop := tendsto_comap
  have hh := ratio_moment (Ω := fun z : A ↦ z.carrier)
    (μ := fun z ↦ z.law) (Y := fun z ↦ z.path) (k := fun z ↦ z.level)
    (K := K) (C := C) (R := R) (m := m) (V := V)
    (Eventually.of_forall fun z ↦ z.walk) (Eventually.of_forall fun z ↦ z.central) hd ht q
  have hl := (tendsto_iff_norm_sub_tendsto_zero.mp hh).eventually
    (gt_mem_nhds (half_pos hε))
  have hu := ((tendsto_rpow_atTop (saving_pos q (by norm_num : 0 < 1))).comp
    (mass_top hd)).atTop_mul_const (half_pos hε)
  filter_upwards [eventually_comap.mp hl,hu.eventually (eventually_gt_atTop D),
    eventually_gt_atTop 0] with t he hc hT
  intro S _ ν _ Y b hw hb x hx
  let y := (∫ z, ratio d Y b t z ^ q ∂ν)
  have he' : ‖y - returnMoment d (center V) q‖ < ε / 2 :=
    he ⟨t,S,ν,Y,b,hw,hb⟩ rfl
  have hxy : |x - y| < ε/2 := lt_of_mul_lt_mul_left (hx.trans_lt hc)
    (Real.rpow_nonneg (visitMass_nonneg ..) _)
  rw [Real.norm_eq_abs] at he'
  exact (abs_sub_le x y _).trans_lt (by linarith)

end Occupation

end
end
end PolynomialVisits
