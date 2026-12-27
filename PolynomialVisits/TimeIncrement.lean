module

public import PolynomialVisits.IndependentPortions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single interval of one target in an arbitrary group -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped NNReal Topology unitInterval BoundedContinuousFunction
variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {D : ι → ι → ℝ}
    {h : ι → ℝ → ℝ} {H u s t z : ℝ}

attribute [local instance] mass_borel mass_countable mass_metrizable
variable {g r : ι → C(I,ℝ)} {μ ν : ι → FiniteMeasure I}
variable {Q : ProbabilityMeasure (ι → FiniteMeasure I)} {q : ℕ} {y : ι → ℝ → ℝ}
    (hh : Probe h H)
variable [DecidableEq ι] {a b : ι} {w : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (ht : s ≤ t)
    (ht' : t ≤ 1) (hd : NonnegForm D) (ha : D a a = 1) (hv : HasTransform Q c D)

def intervalMass (a : ι) (s t : ℝ) (μ : ι → FiniteMeasure I) :=
  (μ a : Measure I).real ((fun r : I ↦ (r : ℝ)) ⁻¹' Set.Ioc s t)

def needle (a : ι) (s t w : ℝ) (b : ι) (u : ℝ) :=
  if b = a then (Set.Ioc s t).indicator (fun _ ↦ w) u else 0

omit [Fintype ι] in
include hw in
theorem needle_probe (a : ι) (s t : ℝ) : Probe (needle a s t w) w := by
  let h := (fun b : ι ↦ if b = a then w else 0)
  have he : needle a s t w =
      restrictTest (fun _ ↦ Set.Ioc s t) (fun b _ ↦ h b) := by
    funext b u
    by_cases hb : b = a <;> simp [needle,h,hb,restrictTest]
  rw [he]
  refine restricted_probe (probe_const h ?_ hw) (fun _ ↦ interval_time ..)
  intro b
  unfold h
  split <;> simp [hw]

theorem needle_eval (a : ι) (s t w : ℝ) (μ : ι → FiniteMeasure I) :
    evalProbe (needle a s t w) μ = w * intervalMass a s t μ := by
  rw [evalProbe,sum_eq_single a]
  · have he : (fun r : I ↦ needle a s t w a r) =
        ((fun r : I ↦ (r : ℝ)) ⁻¹' Set.Ioc s t).indicator (fun _ ↦ w) := by
      ext r
      simp [needle,Set.indicator]
    rw [he,integral_indicator (measurable_subtypeVal measurableSet_Ioc),setIntegral_const,
      smul_eq_mul,intervalMass,mul_comm]
  · intro b _ hb
    simp [needle,hb]
  · simp

include hw hd ha in
theorem needle_response (hu : u ∈ Set.Ioo (0:ℝ) 1) (hi : u ∈ Set.Ioc s t) :
    response D (needle a s t w) (-1) a u = resolvent1 (-1) w u := by
  have he := response_resolves (needle_probe hw a s t) hd neg_one_lt_zero.le a u hu
  rw [advance,sum_eq_single a] at he
  · rw [follow,ha,mul_one,show needle a s t w a u = w by simp [needle,hi]] at he
    have hh := scalar_resolves neg_one_lt_zero.le hw hu.1.le
    apply mul_right_cancel₀ (show (1-(-1)*w*u) ≠ 0 from
      (zero_lt_one.trans_le (denom_le neg_one_lt_zero.le hw hu.1.le)).ne')
    linarith
  · exact fun b _ hb ↦ by simp [follow,needle,hb]
  · simp

include hw hd ha in
theorem needle_integrand (s t : ℝ) (c : ι → ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    -opening c (needle a s t w) (response D (needle a s t w) (-1)) u =
      (Set.Ioc s t).indicator (fraction (-1) (c a) w) u := by
  rw [opening,sum_eq_single a]
  · by_cases hi : u ∈ Set.Ioc s t
    · rw [bonus,needle_response hw hd ha hu hi]
      simp [needle,hi,fraction]
    · simp [bonus,needle,hi]
  · exact fun b _ hb ↦ by simp [bonus,needle,hb]
  · simp

include hw hs ht ht' hd ha hv in
theorem increment_law :
    (∫ μ, exp (-(w * intervalMass a s t μ)) ∂(Q : Measure (ι → FiniteMeasure I))) =
      ((1+s*w)/(1+t*w)) ^ c a := by
  simp_rw [← needle_eval]
  rw [show (∫ μ, exp (-evalProbe (needle a s t w) μ) ∂(Q : Measure (ι → FiniteMeasure I))) =
    transform c D (needle a s t w) from hv (needle_probe hw a s t),transform,← integral_neg]
  have he : (∫ u in Set.Ioo (0:ℝ) 1, -opening c (needle a s t w)
        (response D (needle a s t w) (-1)) u) =
      ∫ u in Set.Ioo (0:ℝ) 1, (Set.Ioc s t).indicator (fraction (-1) (c a) w) u := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact needle_integrand hw hd ha s t c hu
  have ht₀ := hs.trans ht
  rw [he,← integral_Ioc_eq_integral_Ioo,setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hs ht'),primitive_integral neg_one_lt_zero.le hw hs ht,
    rpow_def_of_pos (by positivity),log_div (by positivity) (by positivity),primitive,primitive]
  simp only [neg_mul,sub_neg_eq_add,mul_comm w s,mul_comm w t,one_mul]
  congr 1
  ring

end Occupation

end
end
end PolynomialVisits
