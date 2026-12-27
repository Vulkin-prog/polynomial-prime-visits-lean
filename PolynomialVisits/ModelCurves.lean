module

public import PolynomialVisits.WordLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All mixed test moments in the Gaussian walk model -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {ι : Type*} {H : ℝ} {h : ι → ℝ → ℝ} {q T : ℕ} {x : Fin q → ℝ}
variable {D : ι → ι → ℝ} {c : ι → ℝ} {b : Fin q → ι}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix κ κ ℝ}
    {A : Finset ℝ} {p : ι → ℝ → κ → ℝ}
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {U : ℕ → S → κ → ℤ}
    {d : ι → ℕ → κ → ℤ} {g : Fin q → ℕ}
    {m : κ → ℝ} {K R C : ℝ}
variable {α : Type*} {f : Filter α} {n : α → ℕ} {Ω : α → Type*}
    [∀ z, MeasurableSpace (Ω z)] {μ : ∀ z, Measure (Ω z)}
    {Y : ∀ z, ℕ → Ω z → κ → ℤ} {k : α → ι → ℕ → κ → ℤ}
    (hd : Fintype.card κ = 2) (hv : V.PosDef) (hA : Powers A)
    (hh : Probe h H) (hn : Tendsto n f atTop)
    (hw : ∀ᶠ z in f, GaussianWalk (μ z) (n z) (Y z) m V K C)
    (hk : ∀ᶠ z in f, ∀ a, Follows A m (p a) R (k z a) (n z))
variable [f.IsCountablyGenerated] [Fintype ι]
variable [∀ z, IsProbabilityMeasure (μ z)]

include hd hv hA hh hn hw hk in
/-- Induct on the order itself. The collision error at order q+1 costs
a bounded multiple of the moment at order q divided by the duration. -/
theorem curve_moment (q : ℕ) :
    Tendsto (fun z ↦ (∫ ω, combined (Y z) (k z) (readout h (n z)) (n z) ω ^ q ∂μ z) /
        duration 2 (n z)^q)
      f (𝓝 (center V ^ q * recordMoment (shapes V p) (overlap A p) h q)) := by
  induction q with
  | zero =>
    simp [recordMoment]
    exact tendsto_const_nhds
  | succ q ih =>
    let B := (q:ℝ) * (q+1) / 2 * (Fintype.card ι * H)
    let g z := duration 2 (n z)
    let e z := (∫ ω, combined (Y z) (k z) (readout h (n z)) (n z) ω ^ (q+1) ∂μ z) -
      ((q+1).factorial:ℝ) * wordDiagram (μ z) (Y z) (k z) (readout h (n z)) (q+1) (n z)
    have hu := (ih.const_mul B).div_atTop ((duration_top 2).comp hn)
    have he : Tendsto (fun z ↦ e z / g z^(q+1)) f (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hu
      filter_upwards [hw,hn.eventually (eventually_gt_atTop 0)] with z hz ht
      have ha := word_error hz.meas hz.walk (k z) (hh.bounds (n z)) hh.size q
      have hp : 0 < g z := duration_pos _ ht
      rw [Real.norm_of_nonneg (div_nonneg ha.1 (by positivity)),
        ← mul_div_assoc,div_div,pow_succ]
      exact div_le_div_of_nonneg_right ha.2 (by positivity)
    have hf := ((diagram_limit hd hv hA hh hn hw hk (q+1)).const_mul ((q+1).factorial:ℝ)).add he
    rw [add_zero,mul_left_comm] at hf
    apply hf.congr
    intro z
    dsimp only [e,g]
    ring

def combinedRatio (d : ℕ) (U : ℕ → S → κ → ℤ) (k : ι → ℕ → κ → ℤ) (w : ι → ℕ → ℝ)
    (T : ℕ) (ω : S) := combined U k w T ω / visitMass d T

include hd hv hA hh hn hw hk in
theorem curve_ratio (q : ℕ) :
    Tendsto (fun z ↦ ∫ ω, combinedRatio (Fintype.card κ) (Y z) (k z)
      (readout h (n z)) (n z) ω ^ q ∂μ z)
      f (𝓝 (center V ^ q * recordMoment (shapes V p) (overlap A p) h q)) := by
  have ht := (curve_moment hd hv hA hh hn hw hk q).div
    (((mass_asymptotic (d := 2) (Or.inr rfl)).comp hn).pow q)
    (pow_ne_zero _ (content_pos ..).ne')
  rw [show content 2 1 = 1 by simp [content],one_pow,div_one] at ht
  rw [hd]
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with z hz
  simp only [Pi.div_apply,Function.comp_apply,combinedRatio,div_pow]
  rw [integral_div,div_div_div_cancel_right₀ (pow_ne_zero _ (duration_pos _ hz).ne')]

end Occupation

end
end
end PolynomialVisits
