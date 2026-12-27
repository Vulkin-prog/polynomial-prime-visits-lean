module

public import PolynomialVisits.BlockGamma
public import PolynomialVisits.VectorTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From transforms of scalar counts to the empirical vector -/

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
variable {α' : Type*} {f : Filter α'} {z : α' → Row P H σ B κ}
    {k : α' → ι → ℕ → κ → ℤ}
    (hL : Tendsto (fun u ↦ (z u).L) f atTop) (hT : Tendsto (fun u ↦ (z u).T) f atTop)
    (hR : ∀ᶠ u in f, ∀ b, Follows E (realImage φ (slopes P)) (p b) R (k u b) (z u).T)
variable {v : ι → ℝ} (hv : ∀ a, 0 ≤ v a)

include hφ hd₂ hE hy hL hT hR in
theorem curve_array (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    MomentArray f (fun u ↦ (z u).testLaw φ (k u) y)
      (recordCoeff (shapes (diffusion φ (slopes P)) p) (overlap E p) y) :=
  ⟨Eventually.of_forall fun _ ↦ empirical_finite _ _,
   (hT.eventually (eventually_gt_atTop 1)).mono fun u hu ↦
     empirical_nonneg _ (Row.test_nonneg hφ hy hP hu (k u)),
   curve_moments hφ hd₂ hE hy hL hT hR hP hH hσ hB⟩

omit [Nonempty I] in
include hv in
theorem total_probe : Probe (totalTest v) (∑ a, v a) :=
  probe_const v (fun a ↦ ⟨hv a,single_le_sum (fun b _ ↦ hv b) (mem_univ a)⟩)
    (sum_nonneg fun a _ ↦ hv a)

def Row.totalVector (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (k : ι → ℕ → κ → ℤ) (x : I → ℕ) (b : ι) :=
  countAt (z.process φ) (k b) 1 z.T x / z.normalizer φ

def Row.vectorLaw (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (k : ι → ℕ → κ → ℤ) :=
  empirical z.domain (z.totalVector φ k)

section
variable {z : Row P H σ B κ} {k : ι → ℕ → κ → ℤ}

omit [Nonempty I] in
theorem Row.paired_total (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (k : ι → ℕ → κ → ℤ) (x : I → ℕ) (v : ι → ℝ) :
    paired v (z.totalVector φ k x) = z.tested φ k (totalTest v) x := by
  simp only [paired,totalVector,tested,Occupation.combined,← mul_div_assoc,← sum_div]
  refine congrArg (· / z.normalizer φ) (sum_congr rfl fun a _ ↦ ?_)
  rw [countAt,countAt,mul_sum]
  simp [readout,totalTest]

omit [Nonempty I] [Fintype ι] in
include hφ in
theorem Row.in_cone (hP : ∀ i, Family (P i)) (ht : 1 < z.T)
    (k : ι → ℕ → κ → ℤ) (x : I → ℕ) : z.totalVector φ k x ∈ cone ι :=
  fun _ ↦ div_nonneg (countAt_nonneg _ _ (fun _ _ ↦ zero_le_one) _) (normalizer_pos hφ hP ht).le

omit [Nonempty I] in
include hφ in
theorem Row.vector_cone (hP : ∀ i, Family (P i)) (ht : 1 < z.T)
    (hz : z.domain.Nonempty) (k : ι → ℕ → κ → ℤ) :
    ∀ᵐ x ∂(z.vectorLaw φ k : Measure (ι → ℝ)), x ∈ cone ι :=
  empirical_ae hz fun x _ ↦ in_cone hφ hP ht k x

end

section
variable {z : Row P H σ B κ} {k : ι → ℕ → κ → ℤ}

omit [Nonempty I] in
include hφ hv in
theorem Row.exponential_pair (hP : ∀ i, Family (P i)) (ht : 1 < z.T)
    (hz : z.domain.Nonempty) (k : ι → ℕ → κ → ℤ) :
    (∫ x, exp (-paired v x) ∂(z.vectorLaw φ k : Measure (ι → ℝ))) =
      Occupation.laplace (z.testLaw φ k (totalTest v)) (-1) := by
  rw [vectorLaw,Occupation.laplace,testLaw,empirical_mean hz,empirical_mean hz]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [paired_total,decaying,abs_of_nonneg (test_nonneg hφ (total_probe hv) hP ht k x),neg_one_mul]

omit [Nonempty I] in
include hφ in
theorem Row.mean_size (hP : ∀ i, Family (P i)) (ht : 1 < z.T)
    (hz : z.domain.Nonempty) (k : ι → ℕ → κ → ℤ) :
    (∫ x, sizeOfVec x ∂(z.vectorLaw φ k : Measure (ι → ℝ))) =
      power (z.testLaw φ k (totalTest 1)) 1 := by
  rw [vectorLaw,power,testLaw,empirical_mean hz,empirical_mean hz]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [size_linear (in_cone hφ hP ht k x),paired_total,pow_one]

end

include hφ hd₂ hE hL hT hR in
theorem vector_mean_eventually (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ M, ∀ᶠ u in f, MeanBound sizeOfVec M ((z u).vectorLaw φ (k u)) := by
  have ha := curve_array hφ hd₂ hE (total_probe (v := (1 : ι → ℝ)) fun _ ↦ zero_le_one)
    hL hT hR hP hH hσ hB
  have he := (ha.moments 1).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨recordMoment (shapes (diffusion φ (slopes P)) p) (overlap E p) (totalTest 1) 1 + 1,?_⟩
  filter_upwards [domain_eventually hL hT hP hH hσ hB,hT.eventually (eventually_gt_atTop 1),he]
    with u hu ht hd
  refine ⟨empirical_integrable _ _ _,?_⟩
  rw [Row.mean_size hφ hP ht hu]
  exact le_of_lt hd

include hφ hd₂ hE hL hT hR in
/-- Joint convergence to independent unit-scale gammas, even with lower order displacements. -/
theorem independent_totals (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    (hx : Function.Injective fun a ↦ p a (1/2)) :
    Tendsto (fun u ↦ (z u).vectorLaw φ (k u)) f
      (𝓝 (productGamma (shapes (diffusion φ (slopes P)) p) (fun _ ↦ Occupation.rho_pos ..))) := by
  obtain ⟨M,hm⟩ := vector_mean_eventually hφ hd₂ hE hL hT hR hP hH hσ hB
  have hc := shapes_bound (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2) p
  have hd := domain_eventually hL hT hP hH hσ hB
  have ht := hT.eventually (eventually_gt_atTop 1)
  refine vector_limit hm ?_ (productGamma_cone ..) ?_
  · filter_upwards [hd,ht] with u hu ht'
    exact Row.vector_cone hφ hP ht' hu _
  intro v hv
  have ha := curve_array hφ hd₂ hE (total_probe hv) hL hT hR hP hH hσ hB
  rw [separate_overlap hE hx] at ha
  have he := totals_transform hc hv ha neg_one_lt_zero
  have he' := productGamma_transform (c := shapes (diffusion φ (slopes P)) p)
    (fun _ ↦ Occupation.rho_pos ..) (fun i ↦ (hc i).2) hv neg_one_lt_zero
  simp only [neg_one_mul] at he'
  rw [he']
  refine he.congr' ?_
  filter_upwards [hd,ht] with u hu ht'
  exact (Row.exponential_pair hφ hv hP ht' hu _).symm

include hφ hd₂ hL hT in
/-- The final assertion of Theorem 1.3. All coordinates use the very same integer sample. -/
theorem displaced_joint (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    {x : ι → κ → ℝ} (hx : Function.Injective x) :
    Tendsto (fun u ↦ (z u).vectorLaw φ (fun a ↦ displaced P φ (x a))) f
      (𝓝 (productGamma (fun a ↦ Occupation.rho (diffusion φ (slopes P)) (x a))
        (fun _ ↦ Occupation.rho_pos ..))) := by
  have he : Powers {1/2} := ⟨mem_singleton_self _,by simp⟩
  exact independent_totals (k := fun _ a ↦ displaced P φ (x a)) (p := fun a _ ↦ x a)
    (R := 1) hφ hd₂ he hL hT (Eventually.of_forall fun _ a ↦ displaced_follows P φ (x a) _)
    hP hH hσ hB hx

end Blocks

end
end
end PolynomialVisits
