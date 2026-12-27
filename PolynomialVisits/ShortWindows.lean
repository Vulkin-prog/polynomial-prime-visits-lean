module

public import PolynomialVisits.InitialWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 8.1 with the shorter logarithmic factor and arbitrary real starting times -/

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

variable [DecidableEq I] [∀ i, LinearOrder (J i)] [Nonempty I]
  {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}

def ShortBound (P : ∀ i, J i → ℤ[X]) (H σ B A : ℝ)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (b : ℤ) (U V : ℝ) :=
  ∀ᶠ L : ℝ in atTop, ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M →
    ∀ (T : ℝ) (n : ℕ), 1 ≤ n → (n:ℝ) ≤ T → T+(n-1:ℕ) ≤ M →
    Covered P s (observed L (T+(n-1:ℕ)) B) A →
    ∀ k, Short.Follows k n (realImage φ (slopes P) ()) A →
    ∀ m, ShortEstimates P s (cells P s v₀ N L M) L B T n m φ k b U V

theorem short_bound (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ)
    (hB : 1 ≤ B) (hφ : Function.Surjective φ₁) (ha : 0 ≤ A) (b : ℤ) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ShortBound P H σ B A φ₁ b U V := by
  obtain ⟨c,T₀,hc⟩ := prepare hP hH hσ hB
  have hv := diffusion_pos hφ (show ∀ i, 1 ≤ slopes P i from fun i ↦ (hP i.1).positive i.2)
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  obtain ⟨r,hr⟩ := schemes.{u,v,0,u} hφ
  choose ll hll using fun i ↦ lifts_of_surjective (r i).onto
  obtain ⟨C,hq⟩ := Short.calibrate hv (poolClock_one J c B A)
    (shortDecay J c l) (shortError J c B A φ₁ l)
  let W := lagScale φ₁ σ B b
  let K := faultPrice (r := r) c ll σ B
  let R := max T₀ (max (threshold J c σ B 0 (1/4)) (max (poolClock J c B A) (max (2000/σ) (8*W))))
  let U := (√(2*R)+Occupation.center (diffusion φ₁ (slopes P)))*√R
  let V := (√(2*R)*2)*√R
  let U' := max U (Short.transferPrice C A W K+C)
  let V' := max V (Short.translationPrice C A W K)
  refine ⟨max 0 U',max 0 V',le_max_left ..,le_max_left ..,?_⟩
  unfold ShortBound
  filter_upwards [hc] with L hL
  intro s v₀ N M hS T n hn ht ht' hC k hk m
  rcases le_total T R with h|h
  · exact ShortEstimates.initial hn ht h hv
      ((le_max_left ..).trans (le_max_right ..)) ((le_max_left ..).trans (le_max_right ..)) _ _ _ _ _ _ _
  obtain ⟨h₀,h⟩ := max_le_iff.mp h
  obtain ⟨hz,h⟩ := max_le_iff.mp h
  obtain ⟨hw,h⟩ := max_le_iff.mp h
  obtain ⟨hu,hb⟩ := max_le_iff.mp h
  have D := hL hS (h₀.trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ht'))
  obtain ⟨G⟩ := D.coupling
  exact (D.short G hn ht ht' hC (hr _) hll hz hl hq hw hu hb hk ha m).increase hn
    ((le_max_right ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))

/-- Proposition 8.1. The first constant is uniform in the displacement.
The two simultaneous conclusions hold with √(L (1+log L)) / J^(1/4), L = 1+log J.
The number of dates is denoted by n and the initial date by T. -/
theorem short_windows (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ)
    (hB : 1 ≤ B) (hφ : Function.Surjective φ₁) (ha : 0 ≤ A) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ b : ℤ, ∃ V : ℝ, 0 ≤ V ∧ ShortBound P H σ B A φ₁ b U V := by
  obtain ⟨U,_,hu,_,hh⟩ := short_bound hP hH hσ hB hφ ha 0
  refine ⟨U,hu,fun b ↦ ?_⟩
  obtain ⟨_,V,_,hv,hv'⟩ := short_bound hP hH hσ hB hφ ha b
  refine ⟨V,hv,?_⟩
  unfold ShortBound at *
  filter_upwards [hh,hv'] with L hL hL'
  intro s v₀ N M hS T n hn ht ht' hC k hk m
  exact ⟨(hL hS T n hn ht ht' hC k hk m).1,(hL' hS T n hn ht ht' hC k hk m).2⟩

end Blocks

end
end
end PolynomialVisits
