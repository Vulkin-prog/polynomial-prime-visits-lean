module

public import PolynomialVisits.LocalLaws
public import PolynomialVisits.VisitTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer on the original coupling for arbitrary tests on the enlarged space -/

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

def weightedResidualCost (P : ι → ℤ[X]) (l : κ → ι → ℤ)
    (C σ A B F R₁ : ℝ) (b₀ : ℕ) :=
  weightedBound (Fintype.card ι) b₀ (1/8) (slopeCeiling P + (F + slopeCeiling P))
    (momentCost ι C σ B) (shiftCost ι C σ B A) (peakCost l C σ A B F) R₁

include H hv hf hd ha hr hz hφ hm hα hα' hn hj hκ hq hs h₂' hh in
theorem Prescription.level_transfer (m : ι → Bool) :
    let Z := shiftedZ (W := observed L M B) P s L α m
    let N' := ticks (W := observed L M B) L α
    let K' := transportCost P φ l C σ A B F R₁ a₀ b₀
    (∀ g, UnitTest G₂.measure g →
      (∑ j ∈ core S a₀ d A L α, lawCost (atomScale (Fintype.card κ) j)
        (pushMass φ (shiftResidual G₂.measure (ratesAt P (exp L) B α) N' Z
          g (shift P s L M m) j)) ≤ weightedResidualCost P l C σ A B F R₁ b₀) ∧
      ∑ j ∈ S, atomScale (Fintype.card κ) j *
        (⨆ k, ‖coupledGap G₂.measure Z N' g φ j k‖^2) ≤ K') ∧
    ∀ (a : ℕ → κ → ℤ) (w : ℕ → ℂ),
      (∫ z, ‖∑ j ∈ S, w j * visitDiff Z N' φ a j z‖ ∂G₂.measure) ≤
        √(∑ j ∈ S, ‖w j‖^2 / atomScale (Fintype.card κ) j) * √K' := by
  have hL := H.regime.length
  have ho := H.observations G₂ hz hf hα hα' hn le_rfl hj
  have hg := H.joint G₂ hv hm hz hd ha hr hf hα hα' hn m hs h₂' hh
    (core_range (a := a₀) (d := d) (A := A) (L := L) (α := α) hj)
    (fun _ h ↦ (mem_filter.mp h).2.2)
  have he := bad_scales (a := a₀) (d := d) (A := A)
    hL H.scale.log_length hz hj hn hα hα' hκ
  have hp := H.grid_peak hv hf hd ha hr hz hφ hα hn hj G₂ m
  have hw : Atoms G₂.measure (ratesAt P (exp L) B α) (shiftedZ P s L α m)
      (core S a₀ d A L α) φ (atomScale (Fintype.card κ)) (peakCost l C σ A B F) R₁ :=
    hq.atoms (fun _ h ↦ ho.range (core_subset h)) (peakCost_nonneg ..)
      (fun j h ↦ hp j (core_subset h))

  constructor
  · intro g h'
    refine ⟨hg.weighted_projection hw h',sum_sup_bound
      (fun _ h ↦ scale_pos_time (ho.positive_time h)) (fun a ↦ ?_)⟩
    exact hg.transfer hw hκ hq (fun _ h ↦ ho.range (core_subset h)) h' core_subset
      (fun _ h ↦ ho.positive_time h) (fun _ _ ↦ Measurable.of_discrete) ho.meas
      (fun j h ↦ hp j (mem_sdiff.mp h).1) (fun _ h k ↦ ho.peak hq (mem_sdiff.mp h).1 k) he a
  exact hg.visit_transfer hw hκ hq (fun _ h ↦ ho.range (core_subset h)) core_subset
    (fun _ h ↦ ho.positive_time h) (fun _ _ ↦ Measurable.of_discrete) ho.meas
    (fun j h ↦ hp j (mem_sdiff.mp h).1) (fun _ h k ↦ ho.peak hq (mem_sdiff.mp h).1 k) he

end
end
end PolynomialVisits.Valuations
