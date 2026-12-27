module

public import PolynomialVisits.BlockCentral
public import PolynomialVisits.PlanarScale
public import PolynomialVisits.HalfGaussian
public import PolynomialVisits.Empirical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The central distribution limits in Theorem 1.3 -/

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

variable [Nonempty I]
variable {α' : Type*} {f : Filter α'} {z : α' → Row P H σ B κ}
    (hL : Tendsto (fun a ↦ (z a).L) f atTop) (hT : Tendsto (fun a ↦ (z a).T) f atTop)
    (hR : ∀ᶠ a in f, Central (realImage φ (slopes P)) R (z a).target (z a).T)

/-- The probability law of the actual count divided by a deterministic scale. -/
def Row.law (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (W : ℝ) :=
  empirical z.domain fun x ↦ countAt (z.process φ) z.target 1 z.T x / W

omit [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ] [Nonempty I] in
theorem Row.power_law {z : Row P H σ B κ} (hz : z.domain.Nonempty) (ht : 0 < z.T)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (W : ℝ) (q : ℕ) :
    power (z.law φ W) q = z.stat φ q * (visitMass (Fintype.card κ) z.T / W)^q := by
  rw [power,law,empirical_mean hz,stat,sampleMoment,div_mul_eq_mul_div,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_pow,Occupation.ratio,div_mul_div_cancel₀ (visitMass_pos _ ht).ne']

omit [Fintype κ] [DecidableEq I] [DecidableEq κ] [Nonempty I] in
include hL hT in
theorem domain_eventually (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∀ᶠ a in f, (z a).domain.Nonempty := by
  obtain ⟨c,M₀,hc⟩ := prepare hP hH hσ hB
  filter_upwards [hL.eventually hc,
    hT.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M₀))] with a ha ht
  have D' := ha (z a).data (ht.trans (z a).horizon)
  obtain ⟨G'⟩ := D'.coupling
  obtain ⟨x,hx⟩ := G'.uniform.1.exists
  exact ⟨_,hx⟩

include hφ hd hL hT hR in
theorem rescaled_moments (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    {W : α' → ℝ} {a : ℝ}
    (hw : Tendsto (fun u ↦ visitMass (Fintype.card κ) (z u).T / W u) f (𝓝 a)) (q : ℕ) :
    Tendsto (fun u ↦ power ((z u).law φ (W u)) q) f
      (𝓝 (returnMoment (Fintype.card κ) (Occupation.center (diffusion φ (slopes P))) q * a^q)) := by
  refine ((central_moments hφ hd hL hT hR hP hH hσ hB q).mul (hw.pow q)).congr' ?_
  filter_upwards [domain_eventually hL hT hP hH hσ hB,hT.eventually (eventually_gt_atTop 0)]
    with u hu ht
  exact (Row.power_law hu ht φ (W u) q).symm

omit [Fintype κ] [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ] [Nonempty I] in
theorem law_of_powers [f.IsCountablyGenerated] {W : α' → ℝ} {a : ℝ} {Q : ProbabilityMeasure ℝ}
    (hw : ∀ᶠ u in f, 0 ≤ W u) (hm : FinitePowers Q) (hp' : Positive Q)
    (ha : 0 < a) (hc : ∀ q : ℕ, power Q q ≤ q.factorial * a^q)
    (h : ∀ q, Tendsto (fun u ↦ power ((z u).law φ (W u)) q) f (𝓝 (power Q q))) :
    Tendsto (fun u ↦ (z u).law φ (W u)) f (𝓝 Q) := by
  refine tendsto_iff_seq_tendsto.mpr fun seq hs ↦
    positive_moments (Eventually.of_forall fun _ ↦ empirical_finite _ _) hm ?_ hp' ha hc
      (fun q ↦ (h q).comp hs)
  filter_upwards [hs.eventually hw] with n hn
  exact empirical_nonneg _ fun x ↦ div_nonneg
    (countAt_nonneg _ _ (fun _ _ ↦ zero_le_one) x) hn

include hφ hL hT hR in
theorem line_moments (hd₁ : Fintype.card κ = 1) (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (q : ℕ) :
    Tendsto (fun a ↦ power ((z a).law φ (√((z a).T:ℝ))) q) f
      (𝓝 (power (folded √(diffusion φ (slopes P)).det) q)) := by
  have hp' : (diffusion φ (slopes P)).PosDef :=
    diffusion_pos hφ fun p ↦ (hP p.1).positive p.2
  have he := rescaled_moments hφ (Or.inl hd₁) hL hT hR hP hH hσ hB
    (W := fun a ↦ √((z a).T:ℝ)) (a := 2) (by rw [hd₁]; exact mass_line.comp hT) q
  rw [hd₁,line_main,Occupation.center_eq,hd₁,pow_one] at he
  rwa [folded_formula (sqrt_pos.2 hp'.det_pos)]

include hφ hL hT hR in
theorem line_limit [f.IsCountablyGenerated] (hd₁ : Fintype.card κ = 1)
    (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun a ↦ (z a).law φ (√((z a).T:ℝ))) f
      (𝓝 (folded √(diffusion φ (slopes P)).det)) := by
  have hp' : (diffusion φ (slopes P)).PosDef :=
    diffusion_pos hφ fun p ↦ (hP p.1).positive p.2
  have hr := sqrt_pos.2 hp'.det_pos
  refine law_of_powers (Eventually.of_forall fun _ ↦ sqrt_nonneg _) (folded_finite _)
    (folded_positive hr)
    (show 0 < content 1 1 * (1 / (√(2*π)*√(diffusion φ (slopes P)).det)) by
      rw [content_one]; positivity) ?_ (line_moments hφ hL hT hR hd₁ hP hH hσ hB)
  intro q
  rw [folded_formula hr]
  exact main_bound (Or.inl rfl) (by positivity) q

include hφ hL hT hR in
theorem plane_moments (hd₂ : Fintype.card κ = 2) (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (q : ℕ) :
    Tendsto (fun a ↦ power ((z a).law φ (Occupation.center (diffusion φ (slopes P)) * log ((z a).T:ℝ))) q)
      f (𝓝 (power expLaw q)) := by
  have hp' : (diffusion φ (slopes P)).PosDef :=
    diffusion_pos hφ fun p ↦ (hP p.1).positive p.2
  have he := rescaled_moments hφ (Or.inr hd₂) hL hT hR hP hH hσ hB
    (W := fun a ↦ (Occupation.center (diffusion φ (slopes P)) * log ((z a).T:ℝ)))
    (a := 1 / Occupation.center (diffusion φ (slopes P))) (by
      rw [hd₂]
      refine ((mass_plane.comp hT).div_const _).congr fun a ↦ ?_
      rw [Function.comp_apply,div_div,mul_comm]) q
  rwa [hd₂,plane_main (Occupation.center_pos hp')] at he

include hφ hL hT hR in
theorem plane_limit [f.IsCountablyGenerated] (hd₂ : Fintype.card κ = 2)
    (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun a ↦ (z a).law φ (Occupation.center (diffusion φ (slopes P)) * log ((z a).T:ℝ))) f (𝓝 expLaw) := by
  have hp' : (diffusion φ (slopes P)).PosDef :=
    diffusion_pos hφ fun p ↦ (hP p.1).positive p.2
  refine law_of_powers ?_ (gamma_powers one_pos) (gamma_nonneg 1) one_pos (by simp)
    (plane_moments hφ hL hT hR hd₂ hP hH hσ hB)
  filter_upwards [hT.eventually (eventually_ge_atTop 1)] with a ha
  exact mul_nonneg (Occupation.center_pos hp').le
    (log_nonneg (by exact_mod_cast ha))

end Blocks

end
end
end PolynomialVisits
