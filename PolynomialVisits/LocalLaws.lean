module

public import PolynomialVisits.GridPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite arithmetic proof of the two uniform local upper bounds -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {m : ι → Bool} {Y : ℕ → ℝ}

variable {A H₀ D₀ F J G : ℝ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hf : RateError P B F) (hd : Carrier P s d)
    (ha : 0 ≤ A) (hr : log d ≤ A*L)
    (hz : 3/2 ≤ cutAt (exp L) M) (hu : u₀ ≤ 2*t^2)
    (h₀ : onset ι C A B F ≤ t) (hφ : Lifts φ l) (ht : t ≤ M)
    (h₁ : sieveThreshold C (σ/2000) ≤ u₀) (h₂ : u₀ ≤ sieveParam L M)
    (hg : (64*C*(8*B+12))^2 ≤ u₀)
    (hT : band L M u₀ ⊆ observed L M B)
variable {a₀ n₀ b₀ : ℕ} (hm : 32 ≤ M)
  (hα : 0 ≤ α) (hα' : α ≤ 1) (hn : (n₀:ℝ) + α ≤ M)
variable {R₀ : Matched P s E (observed L M B)}
  (G₀ : WithCounts R₀) {J₀ : ℕ} {R₁ : ℝ} {a : κ → ℤ}
  (hj : S ⊆ Icc 1 n₀) (hκ : 0 < Fintype.card κ)
  (hq : PoissonBounds φ (slopeCeiling P) (2 * (F+slopeCeiling P)) R₁)

open MeasureTheory ProbabilityTheory
variable {R₂ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₂ : WithCounts R₂) (hs : 16 ≤ a₀) (h₂' : 2 * (F + slopeCeiling P) ≤ a₀)
  (hh : 1 + 3 * (F + slopeCeiling P) ≤ b₀)

def LocalOn (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (φ : (ι → ℤ) →+ (κ → ℤ)) (S : Finset ℕ) (Q R : ℝ) :=
  (∑ j ∈ S, inverseScale (Fintype.card κ) j *
    (⨆ k, |gridGap P s E L B α m φ j k|^2) ≤ Q) ∧
  ∀ f : ℕ → ℂ, (∀ a ∈ E, ‖f a‖ ≤ 1) →
    ∑ j ∈ S, visitWeight (Fintype.card κ) j *
      (⨆ k, ‖testedGap P s E L B α m φ f j k‖^2) ≤ R

include H hv hf hd ha hr hz hφ hm hα hα' hn hj hκ hq hs h₂' hh in
theorem Prescription.local_laws (m : ι → Bool) :
    LocalOn P s (conditioned P s N (frozen L M) v) L B α m φ S
      (unweightedCost P φ l C σ A B F R₁ a₀ b₀)
      (weightedCost P φ l C σ A B F R₁ a₀ b₀) := by
  obtain ⟨R',⟨G'⟩⟩ := H.construct B
  have hL := H.regime.length
  have ho := H.observations G' hz hf hα hα' hn le_rfl hj
  have hg := H.joint G' hv hm hz hd ha hr hf hα hα' hn m hs h₂' hh
    (core_range (a := a₀) (d := d) (A := A) (L := L) (α := α) hj)
    (fun _ h ↦ (mem_filter.mp h).2.2)
  have he := bad_scales (a := a₀) (d := d) (A := A)
    hL H.scale.log_length hz hj hn hα hα' hκ
  have hp := H.grid_peak hv hf hd ha hr hz hφ hα hn hj G' m
  have hb (j : ℕ) (h : j ∈ S) : (j:ℝ)+α ≤ M :=
    (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hj h)).2) α).trans hn

  constructor
  · have ht' := hg.unweighted_levels ho hq hκ core_subset
      (fun _ _ ↦ Measurable.of_discrete) (peakCost_nonneg ..) hp he hφ
    refine le_trans (le_of_eq (sum_congr rfl ?_)) ht'
    intro j h
    rw [G'.gridGap_eq hL (hb j h)]
  intro f h'
  have ht' := hg.weighted_levels ho hq hκ core_subset
    (fun _ _ ↦ Measurable.of_discrete) (peakCost_nonneg ..) hp he hφ (G'.test f h')
  refine le_trans (le_of_eq (sum_congr rfl ?_)) ht'
  intro j h
  rw [G'.testedGap_eq hL (hb j h)]

/-- Both upper bounds of Theorem 1.2 for one integer, with any positive
output dimension. The translated version samples at `j + α` with the same
weights and Gaussian profile as at `j`. The integer grid is `α = 0`. -/
theorem local_laws [LinearOrder ι] (hP : Family P) (hH : 0 ≤ H₀)
    (hσ : 0 < σ) (hB : 1 ≤ B) (hφ' : Function.Surjective φ) (hd' : 0 < Fintype.card κ) :
    ∃ Q R T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v N M}, Setting P s v N H₀ σ B L M → T ≤ M →
      ∀ {n₀ : ℕ} {α : ℝ} {S : Finset ℕ}, 0 ≤ α → α ≤ 1 → (n₀:ℝ)+α ≤ M →
      S ⊆ Icc 1 n₀ →
      ∀ m : ι → Bool, LocalOn P s (conditioned P s N (frozen L M) v) L B α m φ S Q R := by
  obtain ⟨C,A,F,K,T,ha',hu'⟩ := uniform_setting hP hH hσ hB
  obtain ⟨l,hφ⟩ := lifts_of_surjective hφ'
  obtain ⟨R₁,hq⟩ := poisson_bounds hφ' (slopeCeiling P) (2 * (F+slopeCeiling P))
  let a₀ := max 16 ⌈2*(F+slopeCeiling P)⌉₊
  let b₀ := ⌈1+3*(F+slopeCeiling P)⌉₊
  refine ⟨unweightedCost P φ l C σ A B F R₁ a₀ b₀,
    weightedCost P φ l C σ A B F R₁ a₀ b₀,T,?_⟩
  filter_upwards [hu'] with L hl
  intro s v N M H hm' n₀ α S hα hα' hn hj m
  have hc := hl H hm'
  obtain ⟨d,hd,hr'⟩ := hc.carrier
  exact hc.sample.local_laws H.bounded hc.rates hd ha' hr' H.cutoff hφ hc.size
    hα hα' hn hj hd' hq (le_max_left ..)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))) (Nat.le_ceil _) m

end
end
end PolynomialVisits.Valuations
