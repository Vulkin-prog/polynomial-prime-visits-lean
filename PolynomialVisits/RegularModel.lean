module

public import PolynomialVisits.WindowInput
public import PolynomialVisits.PathIncrements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local estimates for the entire discrete model on a translated window -/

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

variable {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}
  {l₁ : Unit → (Σ i, J i) → ℤ} {T : ℝ} {i j : ℕ}
variable [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I]
  {C E : ℝ} {k : ℕ → ℤ} {b : ℤ}
variable (hn : 1 ≤ n) (ht : (n:ℝ) ≤ T) (ht' : T+(n-1:ℕ) ≤ M)
  (hc : Covered P s (observed L (T+(n-1:ℕ)) B) A)

def shortNoise (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (c : Constants I) (B A : ℝ) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) :=
  totalNoise J c 0 (1/4) (rowPrice c B A) (columnBudget φ)

def shortDecay (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I)
    (l : Unit → (Σ i, J i) → ℤ) :=
  jointDecay J c 0 (1/4) l

def shortError (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (c : Constants I) (B A : ℝ) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ))
    (l : Unit → (Σ i, J i) → ℤ) :=
  inversionPrice Unit (shortDecay J c l) (shortNoise J c B A φ)

def ModelReady (P : ∀ i, J i → ℤ[X]) (c : Constants I) (B A C : ℝ)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (l : Unit → (Σ i, J i) → ℤ) :=
  Short.Calibrated (diffusion φ (slopes P)) (poolClock J c B A) (shortDecay J c l)
    (shortError J c B A φ l) C

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Fintype I] [∀ i, Fintype (J i)] [Nonempty I] in
theorem earlier (T : ℝ) (hi : i < n) :
    T+i ≤ T+(n-1:ℕ) :=
  add_le_add_right (Nat.cast_le.mpr (by omega)) T

variable (hl : Lifts φ₁ l₁) (hq : ModelReady P c B A C φ₁ l₁)
  (hz : poolClock J c B A ≤ T)

include D ht' hc hl hq hz in
theorem Prepared.model_local (hi : i < n) (m : ∀ i, J i → Bool) :
    Short.Shape (hitProb G.pathLaw (scalarPath P s L M B T m φ₁ false i)) (T+i) C ∧
    Short.Local G.pathLaw (scalarPath P s L M B T m φ₁ false i) (T+i)
      (realImage φ₁ (slopes P)) (diffusion φ₁ (slopes P)) (shortError J c B A φ₁ l₁) := by
  have he := earlier T hi
  have hu := hz.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) i))
  have hh := D.covered_control G hl hu (he.trans ht')
    (hc.narrow (observed_mono (zero_lt_one.trans_le D.length) he)) m
  exact Short.Calibrated.from_fourier hq rfl hh (fun e ↦ G.path_mass (fun z ↦ z ∈ e)) (fun _ ↦ rfl)

include D hn ht ht' hc hl hq hz in
theorem Prepared.regular (m : ∀ i, J i → Bool) :
    Short.Regular G.pathLaw (scalarPath P s L M B T m φ₁ false) T
      (realImage φ₁ (slopes P) ()) C n := by
  refine Short.Calibrated.path hq hn ht (fun i hi ↦
    (D.model_local G ht' hc hl hq hz hi m).1) (fun i j hij hj ↦
    D.path_independent G hij ((earlier T hj).trans ht') m φ₁) ?_
  intro i j _ hj hu
  have he := earlier T hj
  have h₁ : 1 ≤ T+i := (Nat.one_le_cast.mpr hn).trans
    (ht.trans (le_add_of_nonneg_right (by positivity)))
  have h₂ : poolClock J c B A ≤ T+j-(T+i) := by rwa [add_sub_add_left_eq_sub]
  have hh := D.increment_control G hl h₁ h₂ (he.trans ht')
    (hc.narrow (sdiff_subset.trans (observed_mono (zero_lt_one.trans_le D.length) he))) m
  rw [add_sub_add_left_eq_sub] at hh
  exact Short.Calibrated.from_fourier hq rfl hh (fun e ↦ G.path_mass (fun z ↦ z ∈ e)) (fun _ ↦ rfl)

end Blocks

end
end
end PolynomialVisits
