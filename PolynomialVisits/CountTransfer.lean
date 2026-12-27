module

public import PolynomialVisits.UniformExcess
public import PolynomialVisits.VisitTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring positive excess to the arithmetic counts -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter Matrix
open scoped NNReal Topology
variable {Ω ι κ : Type*} [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {i j T d q : ℕ} {Y : ℕ → Ω → κ → ℤ}
    {K R C : ℝ} {m : κ → ℝ} {V : Matrix κ κ ℝ} {k : ℕ → κ → ℤ}

variable {Z : ℕ → Ω → κ → ℤ} {D : ℝ}

omit [Fintype κ] [MeasurableSpace Ω] in
theorem point_complex (Y : ℕ → Ω → κ → ℤ) (k : ℕ → κ → ℤ) (j : ℕ) (ω : Ω) :
    (point Y k j ω:ℂ) = visit (Y j) (k j) ω := by
  unfold point visit
  split <;> simp

omit [Fintype κ] [MeasurableSpace Ω] in
theorem count_complex (Y : ℕ → Ω → κ → ℤ) (k : ℕ → κ → ℤ) (T : ℕ) (ω : Ω) :
    (countAt Y k 1 T ω:ℂ) = ∑ j ∈ Icc 1 T, visit (Y j) (k j) ω := by
  simp [countAt,point_complex]

omit [IsProbabilityMeasure μ] in
theorem count_transfer [Fintype ι] {N : ι → ℕ → Ω → ℕ}
    {φ : (ι → ℤ) →+ (κ → ℤ)} {X : ℕ → Ω → ι → ℤ}
    (h : (∫ z, ‖∑ j ∈ Icc 1 T, (1:ℂ) * visitDiff X N φ k j z‖ ∂μ) ≤
      √(∑ j ∈ Icc 1 T, ‖(1:ℂ)‖^2 / atomScale (Fintype.card κ) j) * D) :
    (∫ z, |countAt (fun j ↦ φ ∘ X j) k 1 T z - countAt (modelAt φ N) k 1 T z| ∂μ) ≤
      √(visitMass (Fintype.card κ) T) * D := by
  simp only [one_mul,norm_one,one_pow,← visitMass_eq] at h
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards with z
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,count_complex,count_complex,
    ← sum_sub_distrib]
  rfl

theorem ratio_mean (h : ∀ j ∈ Icc 1 T, Measurable (Y j)) (d : ℕ) (k : ℕ → κ → ℤ) :
    Integrable (ratio d Y k T) μ := by
  simpa only [pow_one] using ratio_integrable (μ := μ) h d k 1

omit [Fintype κ] [IsProbabilityMeasure μ] in
theorem ratio_transfer (ht : 0 < T)
    (h : (∫ z, |countAt Z k 1 T z - countAt Y k 1 T z| ∂μ) ≤ √(visitMass d T) * D) :
    (∫ z, |ratio d Z k T z - ratio d Y k T z| ∂μ) ≤ D / √(visitMass d T) := by
  have hp := visitMass_pos d ht
  simp only [ratio,← sub_div,abs_div,abs_of_pos hp,integral_div]
  refine (div_le_div_of_nonneg_right h hp.le).trans_eq ?_
  rw [div_eq_div_iff hp.ne' (by positivity)]
  rw [mul_comm _ D,mul_assoc,mul_self_sqrt hp.le]

universe u

theorem arithmetic_surplus [DecidableEq κ] (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hv : V.PosDef) (m : κ → ℝ) (K C R D : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ {S : Type u} [MeasurableSpace S]
      {ν : Measure S} [IsProbabilityMeasure ν] {Y Z : ℕ → S → κ → ℤ} {b : ℕ → κ → ℤ},
      GaussianWalk ν T Y m V K C → Central m R b T →
      (∀ j ∈ Icc 1 T, Measurable (Z j)) →
      (∫ z, |countAt Z b 1 T z - countAt Y b 1 T z| ∂ν) ≤ √(visitMass (Fintype.card κ) T) * D →
      margin (Fintype.card κ) (center V) / 4 ≤
        surplus ν (center V) (ratio (Fintype.card κ) Z b T) := by
  have hp := margin_pos hd (center_pos hv)
  have he := (tendsto_const_nhds (x := D)).div_atTop
    (Real.tendsto_sqrt_atTop.comp (mass_top hd))
  filter_upwards [uniform_surplus.{u} hd hv m K C R,
    he.eventually (gt_mem_nhds (show 0 < margin (Fintype.card κ) (center V) / 4 by positivity)),
    eventually_gt_atTop 0] with t hs ht ht'
  intro S _ ν _ Y Z b hw hb hz h
  have hh := (hs hw hb).trans (surplus_le _ (ratio_mean hw.meas _ b) (ratio_mean hz (Fintype.card κ) b))
  have hu := (ratio_transfer ht' h).trans ht.le
  linarith

end Occupation

end
end
end PolynomialVisits
