module

public import PolynomialVisits.OneCurve
public import PolynomialVisits.BlockCurves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gamma limits on the arithmetic sample with an arbitrary finite expansion -/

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
    {E : Finset ℝ} {p : ℝ → κ → ℝ}
    (hd₂ : Fintype.card κ = 2) (hE : Powers E)
    (hR : ∀ᶠ u in f, Follows E (realImage φ (slopes P)) p R (z u).target (z u).T)

omit [Nonempty I] in
theorem Row.one_target (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) :
    z.testLaw φ (fun _ : Unit ↦ z.target) wholeTime = z.law φ (z.normalizer φ) := by
  rw [testLaw,law]
  congr 1
  funext b
  simp only [tested,Occupation.combined,Fintype.sum_unique]
  rfl

include hφ hd₂ hE hL hT hR in
theorem gamma_moments (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (q : ℕ) :
    Tendsto (fun u ↦ power ((z u).law φ ((z u).normalizer φ)) q) f
      (𝓝 (power (gammaLaw (Occupation.rho (diffusion φ (slopes P)) (p (1/2))) (Occupation.rho_pos ..)) q)) := by
  have hv : (diffusion φ (slopes P)).PosDef :=
    diffusion_pos hφ fun b ↦ (hP b.1).positive b.2
  have hh : Probe wholeTime 1 := probe_one Unit
  have he := curve_moments (k := fun u _ ↦ (z u).target) (p := fun _ ↦ p) (R := R)
    hφ hd₂ hE hh hL hT (hR.mono fun _ hr _ ↦ hr) hP hH hσ hB q
  rw [curve_gamma hv] at he
  simpa only [Row.one_target] using he

include hφ hd₂ hE hL hT hR in
theorem gamma_limit [f.IsCountablyGenerated] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun u ↦ (z u).law φ ((z u).normalizer φ)) f
      (𝓝 (gammaLaw (Occupation.rho (diffusion φ (slopes P)) (p (1/2))) (Occupation.rho_pos ..))) := by
  have hv : (diffusion φ (slopes P)).PosDef :=
    diffusion_pos hφ fun b ↦ (hP b.1).positive b.2
  have ha := Occupation.rho_pos (diffusion φ (slopes P)) (p (1/2))
  refine law_of_powers ?_ (gamma_powers ha) (gamma_nonneg _) one_pos ?_
    (gamma_moments hφ hL hT hd₂ hE hR hP hH hσ hB)
  · filter_upwards [hT.eventually (eventually_gt_atTop 1)] with u hu
    exact (Row.normalizer_pos hφ hP hu).le
  · intro q
    change power (gammaMeasure _ 1) q ≤ _
    rw [gamma_moment ha,one_pow,mul_one]
    exact shape_bound ha (Occupation.rho_le hv _) q

def displaced (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (x : κ → ℝ) (j : ℕ) := centralPath P φ j + fun b ↦ ⌊√(j:ℝ) * x b⌋

omit [DecidableEq κ] [Nonempty I] in
theorem displaced_follows (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (x : κ → ℝ) (T : ℕ) :
    Follows {1/2} (realImage φ (slopes P)) (fun _ ↦ x) 1 (displaced P φ x) T := by
  intro j hj
  rw [← centralPath_real,curve,sum_singleton,← sqrt_eq_rpow]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦ ?_
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,toRealVec,displaced,Int.cast_add,
    Real.norm_eq_abs,add_sub_add_left_eq_sub]
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le

def Row.atCurve (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (x : κ → ℝ) : Row P H σ B κ := {z with target := displaced P φ x}

include hφ hd₂ hL hT in
/-- The explicit targets of Theorem 1.3, with coordinatewise floors. -/
theorem displaced_limit [f.IsCountablyGenerated] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (x : κ → ℝ) :
    let Q := gammaLaw (Occupation.rho (diffusion φ (slopes P)) x) (Occupation.rho_pos ..)
    let ν := fun u ↦ ((z u).atCurve φ x).law φ (((z u).atCurve φ x).normalizer φ)
    Tendsto ν f (𝓝 Q) ∧ ∀ q, Tendsto (fun u ↦ power (ν u) q) f (𝓝 (power Q q)) := by
  have he : Powers {1/2} := ⟨mem_singleton_self _,by simp⟩
  have hb : ∀ᶠ u in f, Follows {1/2} (realImage φ (slopes P)) (fun _ ↦ x)
      1 ((z u).atCurve φ x).target ((z u).atCurve φ x).T :=
    Eventually.of_forall fun _ ↦ displaced_follows P φ x _
  have hl : Tendsto (fun u ↦ ((z u).atCurve φ x).L) f atTop := hL
  have ht : Tendsto (fun u ↦ ((z u).atCurve φ x).T) f atTop := hT
  have hh := gamma_limit (φ := φ) (p := fun _ ↦ x) (R := 1) (z := fun u ↦ (z u).atCurve φ x)
    hφ hl ht hd₂ he hb hP hH hσ hB
  have hm := gamma_moments (φ := φ) (p := fun _ ↦ x) (R := 1) (z := fun u ↦ (z u).atCurve φ x)
    hφ hl ht hd₂ he hb hP hH hσ hB
  exact ⟨hh,hm⟩

end Blocks

end
end
end PolynomialVisits
