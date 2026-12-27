module

public import PolynomialVisits.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A positive lower bound uniform over all sampling spaces -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter Matrix
open scoped NNReal Topology
variable {α κ : Type*} [Fintype κ] [DecidableEq κ] {l : Filter α} {n i j : α → ℕ}
    {Ω : α → Type*} [∀ z, MeasurableSpace (Ω z)]
    {μ : ∀ z, Measure (Ω z)} [∀ z, IsProbabilityMeasure (μ z)]
    {Y : ∀ z, ℕ → Ω z → κ → ℤ}
    {K R C : ℝ} {m : κ → ℝ} {V : Matrix κ κ ℝ} {k : α → ℕ → κ → ℤ}

theorem model_surplus [l.IsCountablyGenerated]
    (H : ∀ᶠ z in l, GaussianWalk (μ z) (n z) (Y z) m V K C)
    (hk : ∀ᶠ z in l, Central m R (k z) (n z))
    (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hn : Tendsto n l atTop) (hv : V.PosDef) :
    ∀ᶠ z in l, margin (Fintype.card κ) (center V) / 2 ≤
      surplus (μ z) (center V) (ratio (Fintype.card κ) (Y z) (k z) (n z)) := by
  let d := Fintype.card κ
  let a := center V
  let D := truncation d a
  have hh := ratio_moment H hk hd hn
  have h₁ := hh 1
  simp only [pow_one,return_first] at h₁
  have h := (((hh 2).sub (h₁.const_mul a)).sub ((hh 3).div_const D)).div_const D
  have hp := margin_pos hd (center_pos hv)
  have he := h.eventually (lt_mem_nhds (half_lt_self hp))
  filter_upwards [H,he] with z hz ht
  exact ht.le.trans (cubic_surplus (center_pos hv).le (truncation_pos hd (center_pos hv))
    (ratio_nonneg _ _ _ _) (ratio_integrable hz.meas _ _))

universe u

/-- All data allowed to change with the horizon are bundled here. In particular
the constants obtained below do not depend on the probability space. -/
structure Trial (m : κ → ℝ) (V : Matrix κ κ ℝ) (K C R : ℝ) where
  horizon : ℕ
  carrier : Type u
  [space : MeasurableSpace carrier]
  law : Measure carrier
  [prob : IsProbabilityMeasure law]
  path : ℕ → carrier → κ → ℤ
  level : ℕ → κ → ℤ
  walk : GaussianWalk law horizon path m V K C
  central : Central m R level horizon

attribute [local instance] Trial.space Trial.prob

theorem uniform_surplus (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hv : V.PosDef) (m : κ → ℝ) (K C R : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ {S : Type u} [MeasurableSpace S]
      {ν : Measure S} [IsProbabilityMeasure ν] {Z : ℕ → S → κ → ℤ} {b : ℕ → κ → ℤ},
      GaussianWalk ν T Z m V K C → Central m R b T →
      margin (Fintype.card κ) (center V) / 2 ≤
        surplus ν (center V) (ratio (Fintype.card κ) Z b T) := by
  let A := Trial.{u} m V K C R
  let T : A → ℕ := Trial.horizon
  have ht : Tendsto T (comap T atTop) atTop := tendsto_comap
  have hh := model_surplus (Ω := fun z : A ↦ z.carrier)
    (μ := fun z ↦ z.law) (Y := fun z ↦ z.path) (k := fun z ↦ z.level)
    (K := K) (C := C) (R := R) (m := m)
    (Eventually.of_forall fun z ↦ z.walk) (Eventually.of_forall fun z ↦ z.central) hd ht hv
  filter_upwards [eventually_comap.mp hh] with t he
  intro S _ ν _ Z b hw hb
  exact he ⟨t,S,ν,Z,b,hw,hb⟩ rfl

end Occupation

end
end
end PolynomialVisits
