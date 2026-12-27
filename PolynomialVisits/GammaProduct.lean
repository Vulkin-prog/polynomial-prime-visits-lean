module

public import PolynomialVisits.DiagonalLaplace
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product gamma law and its transform -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {ι : Type*} {c v : ι → ℝ} {a s t z u w : ℝ}
variable {h : ι → ℝ → ℝ} {H : ℝ} {α : Type*} {l : Filter α} {P : α → ProbabilityMeasure ℝ}

theorem gamma_laplace (ha : 0 < a) (ha' : a ≤ 1) (hz : z < 0) :
    laplace (gammaLaw a ha) z = exp (-a * log (1-z)) := by
  let Q : ℕ → ProbabilityMeasure ℝ := fun _ ↦ gammaLaw a ha
  have he : (separate : Unit → Unit → ℝ) = same := by
    funext b d; simp [separate,same]
  have hp : MomentArray atTop Q
      (recordCoeff (constantShape a) separate (totalTest (fun _ : Unit ↦ 1))) := by
    rw [he]
    refine ⟨Eventually.of_forall fun _ ↦ gamma_powers ha,
      Eventually.of_forall fun _ ↦ gamma_nonneg a,fun q ↦ ?_⟩
    change Tendsto (fun _ : ℕ ↦ power (gammaLaw a ha) q) atTop
      (𝓝 (recordMoment (constantShape a) same wholeTime q))
    rw [single_moment ha ha']
    exact tendsto_const_nhds
  have hh := totals_transform (fun _ ↦ ⟨ha.le,ha'⟩) (fun _ ↦ zero_le_one) hp hz
  have hw : laplace (gammaLaw a ha) z =
      jointExponent (constantShape a) (fun _ : Unit ↦ 1) z :=
    tendsto_nhds_unique (tendsto_const_nhds (x := laplace (gammaLaw a ha) z)) hh
  simpa [jointExponent,constantShape,primitive] using hw

variable [Fintype ι]

def productLaw (Q : ι → ProbabilityMeasure ℝ) : ProbabilityMeasure (ι → ℝ) :=
  ⟨Measure.pi (fun i ↦ (Q i : Measure ℝ)),by infer_instance⟩

def productGamma (c : ι → ℝ) (hc : ∀ a, 0 < c a) : ProbabilityMeasure (ι → ℝ) :=
  productLaw (fun a ↦ gammaLaw (c a) (hc a))

def cone (ι : Type*) := {x : ι → ℝ | ∀ a, 0 ≤ x a}

theorem productGamma_cone (c : ι → ℝ) (hc : ∀ a, 0 < c a) :
    ∀ᵐ x ∂(productGamma c hc : Measure (ι → ℝ)), x ∈ cone ι := by
  change ∀ᵐ x ∂Measure.pi (fun a ↦ ((gammaLaw (c a) (hc a)) : Measure ℝ)), ∀ b, 0 ≤ x b
  exact ae_all_iff.mpr fun b ↦ (Measure.quasiMeasurePreserving_eval _ b).ae (gamma_nonneg _)

def paired (v x : ι → ℝ) := ∑ a, v a * x a

theorem productGamma_transform (hc : ∀ a, 0 < c a) (hc' : ∀ a, c a ≤ 1)
    (hv : ∀ a, 0 ≤ v a) (hz : z < 0) :
    (∫ x, exp (z * paired v x) ∂(productGamma c hc : Measure (ι → ℝ))) = jointExponent c v z := by
  have he (a : ι) : laplace (gammaLaw (c a) (hc a)) (z * v a) =
      exp (primitive z (c a) (v a) 1) := by
    rcases (hv a).eq_or_lt with ha | ha
    · simp [← ha,primitive,laplace,decaying]
    · simpa only [primitive,mul_one] using
        gamma_laplace (hc a) (hc' a) (mul_neg_of_neg_of_pos hz ha)
  have he' : (∫ x, exp (z * paired v x) ∂(productGamma c hc : Measure (ι → ℝ))) =
      ∫ x : ι → ℝ, ∏ a, decaying (z * v a) (x a) ∂(productGamma c hc : Measure (ι → ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [productGamma_cone c hc] with x hx
    rw [paired,mul_sum,exp_sum]
    exact prod_congr rfl fun a _ ↦ by rw [decaying,abs_of_nonneg (hx a),mul_assoc]
  rw [he',jointExponent,exp_sum]
  refine (integral_fintype_prod_eq_prod (μ := fun a ↦ (gammaLaw (c a) (hc a) : Measure ℝ))
    (fun a ↦ decaying (z * v a))).trans ?_
  exact prod_congr rfl fun a _ ↦ he a

end Occupation

end
end
end PolynomialVisits
