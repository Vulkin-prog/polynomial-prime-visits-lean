module

public import PolynomialVisits.SteinData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform projected Stein estimates on the arithmetic coupling -/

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
  (hq : PoissonBounds φ (slopeCeiling P) (F+slopeCeiling P) R₁)

open MeasureTheory ProbabilityTheory
variable {R₂ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₂ : WithCounts R₂) (hs : 16 ≤ a₀) (h₂' : 2 * (F + slopeCeiling P) ≤ a₀)
  (hh : 1 + 3 * (F + slopeCeiling P) ≤ b₀)
variable (hs' : 64 ≤ a₀) (hgood : ∀ j ∈ S, relevant d A L (j+α))
variable {f₁ : ℕ → ℂ}
  (hf₁ : ∀ a ∈ conditioned P s N (frozen L M) v, ‖f₁ a‖ ≤ 1)

def differenceCost (P : ι → ℤ[X]) (l : κ → ι → ℤ)
    (C σ A B F R₁ : ℝ) (a₀ b₀ : ℕ) :=
  withStart (Fintype.card κ) a₀ 4 (deltaPrice (Fintype.card ι) b₀ (1/8)
    (slopeCeiling P + (F + slopeCeiling P)) (momentCost ι C σ B) (shiftCost ι C σ B A)
    (F + slopeCeiling P) (peakCost l C σ A B F) R₁ (aroundRates P C σ B F))

def steinCost (P : ι → ℤ[X]) (l : κ → ι → ℤ)
    (C σ A B F R₁ : ℝ) (a₀ b₀ : ℕ) :=
  withStart (Fintype.card κ) a₀ (slopeCeiling P + empiricalError P C σ B F + 1)
    (steinPrice (Fintype.card ι) b₀ (1/8) (slopeCeiling P + (F + slopeCeiling P))
      (momentCost ι C σ B) (shiftCost ι C σ B A) (F + slopeCeiling P) (peakCost l C σ A B F)
      R₁ (aroundRates P C σ B F))

theorem short_core (hgood : ∀ j ∈ S, relevant d A L (j+α)) :
    S \ core S a₀ d A L α ⊆ range a₀ := by
  intro j hj'
  obtain ⟨hj',he⟩ := mem_sdiff.mp hj'
  exact mem_range.mpr (lt_of_not_ge (fun h ↦ he (mem_filter.mpr ⟨hj',h,hgood j hj'⟩)))

include H hv hf hd ha hr hz hφ hm hα hα' hn hj hq hs' h₂' hh hgood in
theorem Prescription.stein_comparison (m : ι → Bool) {F₁ : Space ι (observed L M B) → ℂ}
    (hF : UnitTest G₂.measure F₁) (i : ι) :
    let Z := shiftedZ (W := observed L M B) P s L α m
    let Δ := fun j ↦ delta i (deviation G₂.measure Z (targetRate P) F₁ j)
    let D' := fun j ↦ stein i (targetRate P j i) (weightedLaw G₂.measure F₁ (Z j))
    (∀ j ∈ S, Summable (Δ j) ∧ Summable (D' j)) ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (Δ j)) ≤
      differenceCost P l C σ A B F R₁ a₀ b₀ ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (D' j)) ≤
      steinCost P l C σ A B F R₁ a₀ b₀ := by
  let J := core S a₀ d A L α
  have hJ : J ⊆ S := core_subset
  have ho := H.observations G₂ hz hf hα hα' hn le_rfl (hJ.trans hj)
  have hg := H.joint G₂ hv hm hz hd ha hr hf hα hα' hn m (by omega : 16 ≤ a₀) h₂' hh
    (core_range (a := a₀) (d := d) (A := A) (L := L) (α := α) hj)
    (fun _ h ↦ (mem_filter.mp h).2.2)
  have hp := H.grid_peak hv hf hd ha hr hz hφ hα hn (hJ.trans hj) G₂ m
  have hx := hq.atoms ho.linear (peakCost_nonneg ..) hp
  have hi := H.stein_data hv hf hz hm hα hα' hn (hJ.trans hj) hq G₂ m
  have hn' := H.near_target (d := d) (A := A) hf hz hα hα' hn hj hs'
  exact stein_all hg hx hn' hi (aroundRates_nonneg ..) hJ (short_core hgood)
    (fun j _ ↦ Eventually.of_forall (shifted_nonnegative P s L α m j))
    (fun _ _ ↦ Measurable.of_discrete)
    (fun j h ↦ H.law_matched hn hj G₂ m j (mem_sdiff.mp h).1)
    (fun j h ↦ H.mean_ratio hv hf hz hm hα hα' hn hj m j (mem_sdiff.mp h).1) hF i

end
end
end PolynomialVisits.Valuations
