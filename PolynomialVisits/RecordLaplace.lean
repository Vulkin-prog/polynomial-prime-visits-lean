module

public import PolynomialVisits.LaplaceLimit
public import PolynomialVisits.SeriesSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A criterion to identify the joint Laplace functional for all nonnegative amplitudes -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q : ℕ} {ι : Type*} {x : Fin q → ℝ} {u t : ℝ}
variable {D : ι → ι → ℝ} {c : ι → ℝ} {b : Fin q → ι} {a : ι}
    {h L : ι → ℝ → ℝ} {H B : ℝ}
variable [Fintype ι]
variable {z : ℝ} (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hd : ∀ a b, 0 ≤ D a b ∧ D a b ≤ 1)
    (hh : Probe h H) (hl : Terminal L B) (hz : ‖z‖ * (Fintype.card ι * H) < 1)
variable {α : Type*} {l : Filter α} {P : α → ProbabilityMeasure ℝ}
    (hp : MomentArray l P (recordCoeff c D h))

include hc hd hh hl hp in
theorem laplace_formula (hz' : z ≤ 0) (hs : 4*‖z‖ * (Fintype.card ι * H) < 1)
    (hr : Resolves D h z L) :
    Tendsto (fun u ↦ laplace (P u) z) l
      (𝓝 (exp (∫ u in Set.Ioo 0 1, z * opening c h L u))) := by
  have hb : 0 ≤ Fintype.card ι * H := mul_nonneg (by positivity) hh.size
  have h₀ : ‖z‖ * (Fintype.card ι * H) < 1 := by
    linarith [mul_nonneg (norm_nonneg z) hb]
  rw [← series_solution hc hd hh hl h₀ hr]
  exact hp.laplace_small hb (coeff_bound hc D hh) hz' hs
    (by simpa only [coeff_one] using generating_sum hc hh h₀ D ⟨zero_le_one,le_rfl⟩)

include hc hd hh hp in
theorem laplace_all {G : ℝ → ℝ} (hg : AnalyticOnNhd ℝ G (Set.Iio 0))
    (hr : ∀ᶠ z in 𝓝[<] (0:ℝ), ∃ (L : ι → ℝ → ℝ) (B : ℝ), Terminal L B ∧ Resolves D h z L ∧
      G z = exp (∫ u in Set.Ioo 0 1, z * opening c h L u))
    (hz' : z < 0) :
    Tendsto (fun u ↦ laplace (P u) z) l (𝓝 (G z)) := by
  refine hp.continue_laplace hg ?_ hz'
  have he : Tendsto (fun z : ℝ ↦ 4*‖z‖ * (Fintype.card ι * H)) (𝓝[<] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h₀.norm.const_mul 4).mul_const (Fintype.card ι * H)
  filter_upwards [hr,he.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin]
    with y hy ht hy'
  obtain ⟨W,C,hw,hres,hg'⟩ := hy
  rw [hg']
  exact laplace_formula hc hd hh hw hp (show y < 0 from hy').le ht hres

end Occupation

end
end
end PolynomialVisits
