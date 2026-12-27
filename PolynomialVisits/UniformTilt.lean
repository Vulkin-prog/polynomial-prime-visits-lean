module

public import PolynomialVisits.BlockLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform tilted bounds, on compact subsets, for a single fixed matching -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ]
  {R δ x₀ D₀ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ}
  {r : ∀ i, PolynomialVisits.Row (J i)}
  {l : ∀ i, Fin (r i).d → J i → ℤ}

variable [Nonempty I]
  (hs : WeightedScheme (Pair J L M B) φ r) (hl : ∀ i, Lifts (r i).map (l i))
  (hI : Inside L t (joinBlocks m) θ R δ)

variable (ht : threshold J c σ B R δ ≤ t) (ht' : t ≤ M)
  (hx : 0 ≤ x₀) (hx' : x₀ ≤ t^2)
  (hY : Inside L t (joinBlocks m) (angle φ y) R δ)

omit [DecidableEq κ] in
theorem compact_radius {K : Set (κ → ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, tiltRadius y ≤ C := by
  have hc : ContinuousOn (fun y ↦ tiltRadius y) K :=
    continuousOn_finsetSum _ fun i _ ↦ (continuous_apply i).continuousOn.abs
  obtain ⟨C,h⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max C 0,le_max_right ..,fun y hy ↦ (le_abs_self _).trans
    ((show |tiltRadius y| ≤ C by simpa only [Real.norm_eq_abs] using h y hy).trans
      (le_max_left ..))⟩

omit [DecidableEq κ] in
theorem compact_direction {k : κ → ℤ} {C : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D₀)
    (hy : tiltRadius y ≤ C) (ht : 0 ≤ t) (hk : radius k ≤ D₀*t ∨ y = 0) :
    toRealVec k ⬝ᵥ y ≤ C*D₀*t := by
  rcases hk with hk|rfl
  · rw [mul_assoc]
    refine in_direction ht hD hy (fun i ↦ le_trans ?_ hk)
    rw [radius,←sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (single_le_sum (f := fun a ↦ (k a:ℝ)^2)
      (fun a _ ↦ sq_nonneg _) (mem_univ i))
  rw [dotProduct_zero]
  positivity

def InRange (p₀ : ℕ) (L t : ℝ) :=
  ∀ p : ℕ, p.Prime → cutAt (exp L) t < (p:ℝ) → p₀ ≤ p

def LocalTilt (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (C D₀ d : ℝ) :=
  HasSum (fun z ↦ G.coupled z * exp (toRealVec (planLevel P s L M B t m φ false z) ⬝ᵥ y))
    (exp (fullK P s L M B t m (angle φ y))) ∧
  ∀ x : ℝ, 0 ≤ x → x ≤ t^2 → ∀ actualSide : Bool, ∀ k : κ → ℤ,
    (actualSide = true → radius k ≤ D₀*t ∨ y = 0) →
    √t ^ Fintype.card κ * prob G.coupled (fun z ↦
      planLevel P s L M B t m φ actualSide z = k ∧ x ≤ totalD P s L M B z) ≤
        C * exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y -
          d * x * log (2+x))

omit [DecidableEq κ] in
theorem uniform_tilt (P : ∀ i, J i → ℤ[X]) (c : Constants I) (H : ℝ)
    (hσ : 0 < σ) (hB : 1 ≤ B) (hφ : Function.Surjective φ)
    {K : Set (κ → ℝ)} (hK : IsCompact K) {p₀ : ℕ} (hp₀ : p₀.Prime)
    (hregion : ∀ y ∈ K, lambdaPlus (joinBlocks m) (angle φ y) < log p₀) (hD : 0 ≤ D₀) :
    ∃ T C : ℝ, 32 ≤ T ∧ 0 ≤ C ∧
      ∀ {s v₀ N L M}, Prepared P s v₀ N H σ B L M c →
        ∀ (G : Coupling P s v₀ N L M B), ∀ t, T ≤ t → t ≤ M → InRange p₀ L t →
          ∀ y ∈ K, LocalTilt G t m φ y C D₀ (jointRate J σ B) := by
  obtain ⟨R,δ,_,_,_,hU⟩ := compact_projection φ hK hp₀ hregion
  obtain ⟨C,hC,hc⟩ := compact_radius hK
  obtain ⟨r,hr⟩ := schemes.{u,v,w,u} hφ
  choose l hl using fun i ↦ lifts_of_surjective (r i).onto
  refine ⟨threshold J c σ B R δ,localFee (r := r) c l κ σ B R δ (C*D₀),
    (le_max_left ..).trans (threshold_base ..),add_nonneg
      (jointPeak_nonneg hσ hB) (latePeak_nonneg hσ hB),?_⟩
  intro s v₀ N L M D G t ht ht' hp y hy
  have hI := hU L t hp y hy
  have h₀ := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  refine ⟨D.mgf G hI,fun x hx hx' actualSide k hk ↦ ?_⟩
  exact D.tiltlocal G (hr _) hl ht ht' hx hx' hI actualSide k
    (mul_nonneg hC hD) fun h ↦ compact_direction hC hD (hc y hy) (by linarith) (hk h)

omit [DecidableEq κ] in
/-- Proposition 3.1. Every coupling constructed from the sample data works.
The time of stabilization is independent of all tilts and count conventions.
The conclusion for the arithmetic levels covers the whole lattice at y = 0. -/
theorem one_coupling [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ d W T U : ℝ, 0 < d ∧
      ∀ (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)), Function.Surjective φ →
      ∀ m : ∀ i, J i → Bool, ∀ K : Set (κ → ℝ), IsCompact K →
      ∀ p₀ : ℕ, p₀.Prime →
      (∀ y ∈ K, lambdaPlus (joinBlocks m) (angle φ y) < log p₀) →
      ∀ D₀ : ℝ, 0 ≤ D₀ →
      ∃ V C : ℝ, 32 ≤ V ∧ 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
        ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
        Nonempty (Coupling P s v₀ N L M B) ∧
        ∀ G : Coupling P s v₀ N L M B,
          HasSum G.coupled 1 ∧
          (∀ x : ℝ, 0 ≤ x → x ≤ M^2 →
            prob G.coupled (fun z ↦ x ≤ totalD P s L M B z) ≤ W * loss (4*d) x) ∧
          (∀ t, U ≤ t → t ≤ M → prob G.coupled
            (fun z ↦ ∃ i, changed P s L M B t i (z i)) ≤
            Fintype.card I * 45 * exp (-(σ/2000 * t^2 * log (2+t)))) ∧
          (∀ t, V ≤ t → t ≤ M → InRange p₀ L t →
            ∀ y ∈ K, LocalTilt G t m φ y C D₀ d) := by
  obtain ⟨c,T,hc⟩ := prepare hP hH hσ hB
  refine ⟨jointRate J σ B,diffCost J c σ B,T,threshold J c σ B 0 (1/4),
    jointRate_pos J hσ hB,?_⟩
  intro φ hφ m K hK p₀ hp₀ hregion D₀ hD
  obtain ⟨V,C,hV,hC,hU⟩ := uniform_tilt P c H hσ hB hφ hK hp₀ hregion hD
  refine ⟨V,C,hV,hC,?_⟩
  filter_upwards [hc] with L hL
  intro s v₀ N M hs ht
  have D := hL hs ht
  exact ⟨D.coupling,fun G ↦ ⟨G.coupled_mass,
    fun _ hx hx' ↦ D.dtail G hx hx',fun _ h h' ↦ D.same_all G h h',hU D G⟩⟩

end Blocks

end
end
end PolynomialVisits
