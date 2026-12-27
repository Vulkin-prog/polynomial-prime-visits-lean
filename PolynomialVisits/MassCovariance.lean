module

public import PolynomialVisits.QuadraticResponse
public import PolynomialVisits.LimitFunctional
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covariance of the total masses from the degree-two recursion -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval
variable {ι : Type*} [Fintype ι] {c v w : ι → ℝ} {D : ι → ι → ℝ} {a b : ι} {t : ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i)

attribute [local instance] mass_borel mass_countable mass_metrizable
variable {Q : ProbabilityMeasure (ι → FiniteMeasure I)}
    {α : Type*} {l : Filter α} {P : α → ProbabilityMeasure (ι → FiniteMeasure I)}
    (hk : ∀ {h H}, Probe h H → KnownMoments Q c D h)

def massAt (a : ι) (μ : ι → FiniteMeasure I) : ℝ := (μ a).mass

theorem eval_total (v : ι → ℝ) (μ : ι → FiniteMeasure I) :
    evalProbe (totalTest v) μ = ∑ a, v a * massAt a μ := by
  simp [evalProbe,totalTest,integral_const,measureReal_def,← FiniteMeasure.ennreal_mass,massAt,mul_comm]

include hk hv in
theorem total_lp : MemLp (evalProbe (totalTest v)) 2 (Q : Measure (ι → FiniteMeasure I)) :=
  (memLp_two_iff_integrable_sq (eval_measurable (Blocks.total_probe hv)).aestronglyMeasurable).mpr
    (hk (Blocks.total_probe hv) 2).1

include hk hc hd hv in
theorem total_mean :
    (∫ x, evalProbe (totalTest v) x ∂(Q : Measure (ι → FiniteMeasure I))) = firstTerm c v := by
  simpa only [pow_one] using ((hk (Blocks.total_probe hv) 1).2.trans (total_first hc hd hv))

include hk hc hd hv in
theorem total_cov :
    covariance (evalProbe (totalTest v)) (evalProbe (totalTest v)) Q = crossTerm c D v v := by
  have he := (hk (Blocks.total_probe hv) 2).2.trans (total_second hc hd hv)
  rw [covariance_eq_sub (total_lp hv hk) (total_lp hv hk)]
  simp only [Pi.mul_apply,← sq,he,total_mean hc hd hv hk]
  ring

variable [DecidableEq ι]

theorem eval_coord (a : ι) : evalProbe (totalTest (coord a)) = massAt a := by
  ext μ
  simp [eval_total,coord,ite_mul]

include hk in
theorem mass_lp (a : ι) : MemLp (massAt a) 2 (Q : Measure (ι → FiniteMeasure I)) := by
  rw [← eval_coord]
  exact total_lp (coord_nonneg a) hk

include hk hc hd in
theorem mass_mean (a : ι) : (∫ x, massAt a x ∂(Q : Measure (ι → FiniteMeasure I))) = c a := by
  rw [← eval_coord,total_mean hc hd (coord_nonneg a) hk,first_coord]

include hk hc hd in
theorem mass_self (a : ι) : covariance (massAt a) (massAt a) Q = c a * D a a := by
  rw [← eval_coord,total_cov hc hd (coord_nonneg a) hk,cross_coord]

include hk hc hd in
theorem mass_cov (a b : ι) :
    covariance (massAt a) (massAt b) Q = (c a * D a b + c b * D b a) / 2 := by
  have he := total_cov hc hd (v := coord a + coord b)
    (fun i ↦ add_nonneg (coord_nonneg a i) (coord_nonneg b i)) hk
  have hw : evalProbe (totalTest (coord a + coord b)) = massAt a + massAt b := by
    funext μ
    rw [eval_total]
    simp [Pi.add_apply,add_mul,sum_add_distrib,coord,ite_mul]
  have ha := mass_lp hk a
  have hb := mass_lp hk b
  rw [hw,covariance_add_left ha hb (ha.add hb),covariance_add_right ha ha hb,
    covariance_add_right hb ha hb,covariance_comm (X := massAt b) (Y := massAt a),
    mass_self hc hd hk,mass_self hc hd hk,cross_expand] at he
  simp only [cross_coord] at he
  linarith

def massCorrelation (Q : ProbabilityMeasure (ι → FiniteMeasure I)) (a b : ι) :=
  covariance (massAt a) (massAt b) Q / √(variance (massAt a) Q * variance (massAt b) Q)

include hk hc hd in
theorem mass_variance (ha : D a a = 1) : variance (massAt a) Q = c a := by
  rw [← covariance_self (mass_lp hk a).aemeasurable,mass_self hc hd hk,ha,mul_one]

include hk hc hd in
theorem group_covariance (h : c a = c b) (he : D a b = D b a) :
    covariance (massAt a) (massAt b) Q = c a * D a b := by
  rw [mass_cov hc hd hk,h,he]
  ring

include hk hc hd in
theorem group_correlation (ha : D a a = 1) (hb : D b b = 1) (h : c a = c b)
    (hp : 0 < c a) (he : D a b = D b a) : massCorrelation Q a b = D a b := by
  rw [massCorrelation,group_covariance hc hd hk h he,mass_variance hc hd hk ha,
    mass_variance hc hd hk hb,← h,Real.sqrt_mul_self hp.le]
  field_simp

include hk hc hd in
theorem equal_totals (ha : D a a = 1) (hb : D b b = 1) (h : c a = c b)
    (he : D a b = 1) (he' : D b a = 1) :
    massAt a =ᵐ[(Q : Measure (ι → FiniteMeasure I))] massAt b := by
  have hx := mass_lp hk a
  have hy := mass_lp hk b
  have hz := hx.sub hy
  have hw : covariance (massAt a - massAt b) (massAt a - massAt b) Q = 0 := by
    rw [covariance_sub_left hx hy hz,covariance_sub_right hx hx hy,
      covariance_sub_right hy hx hy,covariance_comm (massAt b) (massAt a),
      group_covariance hc hd hk h (he.trans he'.symm),mass_self hc hd hk,mass_self hc hd hk,
      he,ha,hb,h]
    ring
  have hm : (∫ x, (massAt a - massAt b) x ∂(Q : Measure (ι → FiniteMeasure I))) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hx.integrable (by norm_num)) (hy.integrable (by norm_num)),
      mass_mean hc hd hk,mass_mean hc hd hk,h,sub_self]
  rw [covariance_self hz.aemeasurable,variance_of_integral_eq_zero hz.aemeasurable hm] at hw
  have hs := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    ((memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mp hz)).mp hw
  filter_upwards [hs] with x hx'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx')

end Occupation

end
end
end PolynomialVisits
