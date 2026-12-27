module

public import PolynomialVisits.UniformMoment
public import PolynomialVisits.BlockComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All central moment limits on actual changing samples -/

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

include hφ hd in
theorem central_uniform (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    (R : ℝ) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M →
      ∀ {T : ℕ}, T₀ ≤ T → (T:ℝ) ≤ M → ∀ (m : ∀ i, J i → Bool) (k : ℕ → κ → ℤ),
      Central (realImage φ (slopes P)) R k T →
      |sampleMoment (cells P s v₀ N L M) (path P s L B m φ) k q T -
        returnMoment (Fintype.card κ) (Occupation.center (diffusion φ (slopes P))) q| < ε := by
  obtain ⟨c,M₀,hc⟩ := prepare hP hH hσ hB
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  obtain ⟨K,hk,hp⟩ := peak_bound hφ H σ B c P
  obtain ⟨A,hq⟩ := poisson_bounds hφ (ceiling P) (2 * allowance P c)
  have hh := uniform_moment.{max u v} hd (realImage φ (slopes P)) (diffusion φ (slopes P))
    A (gaussianPrice φ l (ceiling P) (2 * allowance P c)) R (momentError P φ c σ B K A q 1) q hε
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (hh.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M₀)).and
      (eventually_gt_atTop 0)))
  refine ⟨T₀,?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hu T ht ht' m k hb
  obtain ⟨hw,hm,hT⟩ := hT₀ T ht
  have D' := h hu (hm.trans ht')
  obtain ⟨G'⟩ := D'.coupling
  exact hw (D'.gaussian G' hl hq ht') hb
    (D'.moment_near G' hl hd hk hp hq ht' hT m k q one_pos)

/-- One actual finite sample, including the horizon and the choice of multiplicities.
The parameters and the targets may change at each step of the limit. -/
structure Row (P : ∀ i, J i → ℤ[X]) (H σ B : ℝ) (κ : Type w) where
  L : ℝ
  M : ℝ
  T : ℕ
  s : ∀ i, J i → ℤ
  v₀ : ∀ i, ℕ → J i → ℕ
  N : I → ℕ
  mask : ∀ i, J i → Bool
  target : ℕ → κ → ℤ
  data : Samples P s v₀ N H σ B L M
  horizon : (T:ℝ) ≤ M

def Row.domain (z : Row P H σ B κ) := cells P z.s z.v₀ z.N z.L z.M

def Row.process (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) :=
  path P z.s z.L B z.mask φ

def Row.stat (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (q : ℕ) :=
  sampleMoment z.domain (z.process φ) z.target q z.T

variable {α' : Type*} {f : Filter α'} {z : α' → Row P H σ B κ}
    (hL : Tendsto (fun a ↦ (z a).L) f atTop) (hT : Tendsto (fun a ↦ (z a).T) f atTop)
    (hR : ∀ᶠ a in f, Central (realImage φ (slopes P)) R (z a).target (z a).T)

include hφ hd hL hT hR in
theorem central_moments (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    (q : ℕ) :
    Tendsto (fun a ↦ (z a).stat φ q) f
      (𝓝 (returnMoment (Fintype.card κ) (Occupation.center (diffusion φ (slopes P))) q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀,h₀⟩ := central_uniform hφ hd hP hH hσ hB R q hε
  filter_upwards [hL.eventually h₀,hT.eventually (eventually_ge_atTop T₀),hR] with a ha ht hr
  rw [Real.dist_eq]
  exact ha (z a).data ht (z a).horizon (z a).mask (z a).target hr

end Blocks

end
end
end PolynomialVisits
