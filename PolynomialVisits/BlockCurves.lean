module

public import PolynomialVisits.UniformCurves
public import PolynomialVisits.BlockMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The arithmetic record formula for moving targets -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations Occupation
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ]
    {l : κ → (Σ i, J i) → ℤ} {T : ℕ} {K R : ℝ}
    (hφ : Function.Surjective φ) (hl : Lifts φ l)
    (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hk : 0 ≤ K) (hp : PeakBound P H σ B c φ K)
    (hq : PoissonBounds φ (ceiling P) (2 * allowance P c) R)

variable [Nonempty I] {ι : Type*} [Fintype ι] {U : ℝ} {w : ι → ℕ → ℝ}
variable {E : Finset ℝ} {p : ι → ℝ → κ → ℝ} {y : ι → ℝ → ℝ}
    (hd₂ : Fintype.card κ = 2) (hE : Powers E) (hy : Probe y U)

include hφ hd₂ hE hy in
theorem curve_uniform (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    (p : ι → ℝ → κ → ℝ) (R : ℝ) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M →
      ∀ {T : ℕ}, T₀ ≤ T → (T:ℝ) ≤ M → ∀ (m : ∀ i, J i → Bool) (k : ι → ℕ → κ → ℤ),
      (∀ a, Follows E (realImage φ (slopes P)) (p a) R (k a) T) →
      |mixedMoment (cells P s v₀ N L M) (path P s L B m φ) k (readout y T) q T -
        Occupation.center (diffusion φ (slopes P)) ^ q *
        recordMoment (shapes (diffusion φ (slopes P)) p) (overlap E p) y q| < ε := by
  obtain ⟨c,M₀,hc⟩ := prepare hP hH hσ hB
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  obtain ⟨K,hk,hp⟩ := peak_bound hφ H σ B c P
  obtain ⟨A,hq⟩ := poisson_bounds hφ (ceiling P) (2 * allowance P c)
  have hv : (diffusion φ (slopes P)).PosDef :=
    diffusion_pos hφ fun b ↦ (hP b.1).positive b.2
  have hh := uniform_curve_moment.{max u v} hd₂ (realImage φ (slopes P)) hv
    A (gaussianPrice φ l (ceiling P) (2 * allowance P c)) R
    (combinedError P φ c σ B K A ι U q 1) hE p hy q hε
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (hh.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M₀)).and
      (eventually_gt_atTop 0)))
  refine ⟨T₀,?_⟩
  filter_upwards [hc] with L ho
  intro s v₀ N M hu T ht ht' m k hb
  obtain ⟨hw,hm,hT⟩ := hT₀ T ht
  have D' := ho hu (hm.trans ht')
  obtain ⟨G'⟩ := D'.coupling
  exact hw (D'.gaussian G' hl hq ht') hb
    (D'.combined_near G' hl (Or.inr hd₂) hk hp hq ht' hT m k (hy.bounds T) hy.size q one_pos)

variable {α' : Type*} {f : Filter α'} {z : α' → Row P H σ B κ}
    {k : α' → ι → ℕ → κ → ℤ}
    (hL : Tendsto (fun u ↦ (z u).L) f atTop) (hT : Tendsto (fun u ↦ (z u).T) f atTop)
    (hR : ∀ᶠ u in f, ∀ b, Follows E (realImage φ (slopes P)) (p b) R (k u b) (z u).T)

include hφ hd₂ hE hy hL hT hR in
theorem curve_raw (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (q : ℕ) :
    Tendsto (fun u ↦ mixedMoment (z u).domain ((z u).process φ) (k u)
      (readout y (z u).T) q (z u).T) f
      (𝓝 (Occupation.center (diffusion φ (slopes P)) ^ q *
        recordMoment (shapes (diffusion φ (slopes P)) p) (overlap E p) y q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀,h₀⟩ := curve_uniform hφ hd₂ hE hy hP hH hσ hB p R q hε
  filter_upwards [hL.eventually h₀,hT.eventually (eventually_ge_atTop T₀),hR] with u hu ht hr
  rw [Real.dist_eq]
  exact hu (z u).data ht (z u).horizon (z u).mask (k u) hr

def Row.normalizer (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) :=
  Occupation.center (diffusion φ (slopes P)) * log (z.T:ℝ)

def Row.tested (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (k : ι → ℕ → κ → ℤ) (y : ι → ℝ → ℝ) (b : I → ℕ) :=
  Occupation.combined (z.process φ) k (readout y z.T) z.T b / z.normalizer φ

def Row.testLaw (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (k : ι → ℕ → κ → ℤ) (y : ι → ℝ → ℝ) :=
  empirical z.domain (z.tested φ k y)

omit [Nonempty I] in
theorem Row.power_test {z : Row P H σ B κ} (hz : z.domain.Nonempty) (ht : 0 < z.T)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (k : ι → ℕ → κ → ℤ) (y : ι → ℝ → ℝ) (q : ℕ) :
    power (z.testLaw φ k y) q =
      mixedMoment z.domain (z.process φ) k (readout y z.T) q z.T *
        (visitMass (Fintype.card κ) z.T / z.normalizer φ)^q := by
  rw [power,testLaw,empirical_mean hz,mixedMoment,div_mul_eq_mul_div,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_pow,combinedRatio,div_mul_div_cancel₀ (visitMass_pos _ ht).ne']
  rfl

include hφ hd₂ hE hy hL hT hR in
/-- All moments of the sum of tested masses at the normalization of (measure). -/
theorem curve_moments (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (q : ℕ) :
    Tendsto (fun u ↦ power ((z u).testLaw φ (k u) y) q) f
      (𝓝 (recordMoment (shapes (diffusion φ (slopes P)) p) (overlap E p) y q)) := by
  have hp' : (diffusion φ (slopes P)).PosDef :=
    diffusion_pos hφ fun b ↦ (hP b.1).positive b.2
  have hw : Tendsto (fun u ↦ visitMass (Fintype.card κ) (z u).T / (z u).normalizer φ)
      f (𝓝 (1 / Occupation.center (diffusion φ (slopes P)))) := by
    rw [hd₂]
    refine ((mass_plane.comp hT).div_const _).congr fun a ↦ ?_
    rw [Function.comp_apply,div_div,mul_comm,Row.normalizer]
  have he := (curve_raw hφ hd₂ hE hy hL hT hR hP hH hσ hB q).mul (hw.pow q)
  rw [one_div,inv_pow,mul_comm (_ ^ q),mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (Occupation.center_pos hp').ne'),mul_one] at he
  refine he.congr' ?_
  filter_upwards [domain_eventually hL hT hP hH hσ hB,hT.eventually (eventually_gt_atTop 0)]
    with u hu ht
  exact (Row.power_test hu ht φ (k u) y q).symm

omit [Nonempty I] in
include hφ in
theorem Row.normalizer_pos (hP : ∀ i, Family (P i)) {z : Row P H σ B κ} (ht : 1 < z.T) :
    0 < z.normalizer φ :=
  mul_pos (Occupation.center_pos (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2))
    (log_pos (by exact_mod_cast ht))

omit [Nonempty I] in
include hφ hy in
theorem Row.test_nonneg (hP : ∀ i, Family (P i)) {z : Row P H σ B κ} (ht : 1 < z.T)
    (k : ι → ℕ → κ → ℤ) (b : I → ℕ) :
    0 ≤ z.tested φ k y b :=
  div_nonneg (sum_nonneg fun a _ ↦ countAt_nonneg _ _ (fun j hj ↦ (hy.bounds _ a j hj).1) _)
    (Row.normalizer_pos hφ hP ht).le

end Blocks

end
end
end PolynomialVisits
