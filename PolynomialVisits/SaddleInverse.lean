module

public import PolynomialVisits.SaddleDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniqueness for all saddles and the uniform inverse near the drift -/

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

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

variable {τ w₀ d₀ C₀ : ℝ} {costs : I → ℝ} {T : Finset ℕ}
    {l : κ → (Σ i, J i) → ℤ}


variable [DecidableEq κ] (hl : Lifts φ l)
variable {K : Set (κ → ℝ)} {k k' : κ → ℤ} {V₀ C E U x₀ : ℝ}
open Matrix

include hl in
theorem velocity_injective (hb : ∀ i, 1 ≤ slopes P i) : Function.Injective (velocity P φ) := by
  intro u v huv
  let f (i : Σ i, J i) :=
    slopes P i * ((exp (angle φ u i) - exp (angle φ v i)) * (angle φ u i - angle φ v i))
  have hz : (∑ i, f i) = 0 := by
    have hh : velocity P φ u ⬝ᵥ (u-v) - velocity P φ v ⬝ᵥ (u-v) = 0 := by rw [huv,sub_self]
    rw [velocity,velocity,angle_dot,angle_dot,←sum_sub_distrib] at hh
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) hh
    simp only [f,shifted,angle,dotProduct_sub]
    ring
  have he (i) (h : angle φ u i ≠ angle φ v i) : 0 < f i := by
    refine mul_pos (zero_lt_one.trans_le (hb i)) ?_
    rcases lt_or_gt_of_ne h with h|h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_exp.mpr h)) (sub_neg.mpr h)
    exact mul_pos (sub_pos.mpr (exp_lt_exp.mpr h)) (sub_pos.mpr h)
  have hn : ∀ i, 0 ≤ f i := by
    intro i
    by_cases h : angle φ u i = angle φ v i
    · simp [f,h]
    exact (he i h).le
  have ha : angle φ u = angle φ v := by
    funext i
    by_contra h
    exact (he i h).ne' ((sum_eq_zero_iff_of_nonneg (fun i _ ↦ hn i)).mp hz i (mem_univ i))
  funext i
  rw [←hl.represent u i,←hl.represent v i,ha]

include hl in
theorem saddle_unique (hb : ∀ i, 1 ≤ slopes P i) (ht : 0 < t) {u v : κ → ℝ}
    (hu : Saddle P φ t k u) (hv : Saddle P φ t k v) : u = v :=
  velocity_injective hl hb (smul_right_injective _ ht.ne' (hu.trans hv.symm))

include hl in
theorem velocity_inverse (hb : ∀ i, 1 ≤ slopes P i) (hK : K ∈ 𝓝 0) :
    ∃ (g : (κ → ℝ) → κ → ℝ) (C ε : ℝ), 0 ≤ C ∧ 0 < ε ∧
      ∀ z, ‖z-realImage φ (slopes P)‖ ≤ ε →
      velocity P φ (g z) = z ∧ g z ∈ K ∧ ‖g z‖ ≤ C * ‖z-realImage φ (slopes P)‖ := by
  let V := curvature P φ 0
  have hv : IsUnit V := (curvature_pos hl hb 0).isUnit
  have hi : Function.Bijective V.mulVecLin :=
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hv,Matrix.mulVec_surjective_iff_isUnit.mpr hv⟩
  let e := (LinearEquiv.ofBijective V.mulVecLin hi).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (velocity P φ) (e : (κ → ℝ) →L[ℝ] (κ → ℝ)) 0 :=
    velocity_deriv P φ 0
  let g := he.localInverse (velocity P φ) e 0
  let b := velocity P φ 0
  have h₀ : g b = 0 := he.localInverse_apply_image
  have h₁ : b = realImage φ (slopes P) := by
    have ha : angle φ 0 = 0 := by funext i; simp [angle]
    unfold b velocity
    rw [ha,shifted_zero]
  have hg : ContinuousAt g b := he.localInverse_continuousAt
  have hk : ∀ᶠ z in 𝓝 b, g z ∈ K := hg (by rwa [h₀])
  obtain ⟨C,hC,hc⟩ := he.to_localInverse.hasFDerivAt.isBigO_sub.exists_nonneg
  have hh : ∀ᶠ z in 𝓝 b, velocity P φ (g z) = z ∧ g z ∈ K ∧ ‖g z‖ ≤ C * ‖z-b‖ := by
    filter_upwards [he.eventually_right_inverse,hk,hc.bound] with z hz h' h''
    refine ⟨hz,h',?_⟩
    change ‖g z - g b‖ ≤ C * ‖z-b‖ at h''
    rwa [h₀,sub_zero] at h''
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hh
  rw [←h₁]
  exact ⟨g,C,ε/2,hC,half_pos hε,fun z hz ↦ h (by rw [dist_eq_norm]; linarith)⟩

end Blocks

end
end
end PolynomialVisits
