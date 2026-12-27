module

public import PolynomialVisits.BlockCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convergence of the arithmetic covariance and normalized correlation -/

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

attribute [local instance] mass_borel mass_countable mass_metrizable
variable {g : ι → C(unitInterval,ℝ)} (hg : ∀ a t, 0 ≤ g a t)
variable {Q : ProbabilityMeasure (ι → FiniteMeasure unitInterval)}
    (hw : Tendsto (fun u ↦ (z u).measureLaw φ (k u)) f (𝓝 Q))

variable [DecidableEq ι] [f.NeBot]

variable {a₁ a₂ : ι} (he : p a₁ (1/2) = p a₂ (1/2))

include hφ hd₂ hE hL hT hR hw in
theorem mass_limit (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (a : ι) :
    Tendsto (fun u ↦ ∫ x, massAt a x ∂((z u).measureLaw φ (k u) : Measure (ι → FiniteMeasure unitInterval))) f
      (𝓝 (∫ x, massAt a x ∂(Q : Measure (ι → FiniteMeasure unitInterval)))) := by
  have ht := total_probe (coord_nonneg a)
  have he := measure_moment hφ hd₂ hE ht hL hT hR hP hH hσ hB 1
  rw [← (limit_moments hφ hd₂ hE ht hL hT hR hw hP hH hσ hB 1).2] at he
  simpa only [pow_one,eval_coord] using he

include hφ hd₂ hE hL hT hR hw in
theorem mass_product_limit (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (a b : ι) :
    Tendsto (fun u ↦ ∫ x, (massAt a * massAt b) x ∂((z u).measureLaw φ (k u) : Measure (ι → FiniteMeasure unitInterval))) f
      (𝓝 (∫ x, (massAt a * massAt b) x ∂(Q : Measure (ι → FiniteMeasure unitInterval)))) := by
  let r (i : Fin 2) := if i = 0 then a else b
  have he (i : Fin 2) := total_probe (coord_nonneg (r i))
  have hl := joint_moments hφ hd₂ hE hL hT hR hw he hP hH hσ hB
  simpa [r,Fin.prod_univ_two,eval_coord] using hl.2

include hφ hd₂ hE hL hT hR hw in
theorem covariance_limit (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (a b : ι) :
    Tendsto (fun u ↦ covariance (massAt a) (massAt b) ((z u).measureLaw φ (k u))) f
      (𝓝 (covariance (massAt a) (massAt b) Q)) := by
  have hk : ∀ {y U}, Probe y U → KnownMoments Q (shapes (diffusion φ (slopes P)) p) (overlap E p) y :=
    all_moments hφ hd₂ hE hL hT hR hw hP hH hσ hB
  have he (u : α') (b : ι) : MemLp (massAt b) 2 ((z u).measureLaw φ (k u) : Measure (ι → FiniteMeasure unitInterval)) :=
    (memLp_two_iff_integrable_sq (empirical_integrable _ _ _).aestronglyMeasurable).mpr
      (empirical_integrable _ _ _)
  have hm := mass_limit hφ hd₂ hE hL hT hR hw hP hH hσ hB
  rw [covariance_eq_sub (mass_lp hk a) (mass_lp hk b)]
  simp_rw [fun u ↦ covariance_eq_sub (he u a) (he u b)]
  exact (mass_product_limit hφ hd₂ hE hL hT hR hw hP hH hσ hB a b).sub ((hm a).mul (hm b))

include hφ hd₂ hE hL hT hR hw in
theorem variance_limit (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (a : ι) :
    Tendsto (fun u ↦ variance (massAt a) ((z u).measureLaw φ (k u))) f
      (𝓝 (variance (massAt a) Q)) := by
  have he := covariance_limit hφ hd₂ hE hL hT hR hw hP hH hσ hB a a
  have hm : Measurable (massAt a) := by
    rw [← eval_coord]
    exact eval_measurable (total_probe (coord_nonneg a))
  simpa only [covariance_self hm.aemeasurable] using he

include hφ hd₂ hE hL hT hR hw he in
theorem correlation_limit (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun u ↦ covariance (massAt a₁) (massAt a₂) ((z u).measureLaw φ (k u))) f
      (𝓝 (shapes (diffusion φ (slopes P)) p a₁ * overlap E p a₁ a₂)) ∧
    Tendsto (fun u ↦ massCorrelation ((z u).measureLaw φ (k u)) a₁ a₂) f
      (𝓝 (1 - 2*separation E (p a₂) (p a₁))) := by
  have hg := group_totals hφ hd₂ hE hL hT hR hw he hP hH hσ hB
  have hv := variance_limit hφ hd₂ hE hL hT hR hw hP hH hσ hB
  have hf := covariance_limit hφ hd₂ hE hL hT hR hw hP hH hσ hB a₁ a₂
  have hp (a : ι) : 0 < variance (massAt a) Q := by
    have hc := shapes_bound (diffusion_pos hφ fun b ↦ (hP b.1).positive b.2) p
    have hk : ∀ {y U}, Probe y U → KnownMoments Q (shapes (diffusion φ (slopes P)) p) (overlap E p) y :=
      all_moments hφ hd₂ hE hL hT hR hw hP hH hσ hB
    rw [mass_variance hc (overlap_bound hE p) hk (by simp [overlap])]
    exact Occupation.rho_pos ..
  rw [← hg.1,← hg.2]
  exact ⟨hf,hf.div ((hv a₁).mul (hv a₂)).sqrt (Real.sqrt_pos.mpr
    (mul_pos (hp _) (hp _))).ne'⟩

end Blocks

end
end
end PolynomialVisits
