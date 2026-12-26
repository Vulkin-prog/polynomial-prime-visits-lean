module

public import PolynomialVisits.ArithmeticVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform arithmetic hypotheses for one integer on a translated interval -/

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

variable {A α H₀ D₀ F : ℝ} {a₀ n₀ h₀ : ℕ}

omit [Fintype ι] in
/-- The left endpoint of the sampling interval is incorporated in each shift.
This only increases the common exponent by one. -/
theorem ShiftBound.translate (hs : ShiftBound s H₀ L) {u : ℤ} (hu : |(u:ℝ)| ≤ exp (H₀*L))
    (hl : 1 ≤ L) : ShiftBound (fun i ↦ u + s i) (H₀+1) L := by
  intro i
  rw [Int.cast_add,add_mul,one_mul,exp_add]
  have hw : 2 ≤ exp L := by linarith [add_one_le_exp L]
  exact (abs_add_le ..).trans ((add_le_add hu (hs i)).trans
    (by nlinarith [exp_pos (H₀*L)]))

/-- Assumptions involving the varying integer interval, translations and prescription.
No probability bound or existence of a coupling is included here. -/
structure Setting (P : ι → ℤ[X]) (s : ι → ℤ) (v : ℕ → ι → ℕ) (N : ℕ)
    (H₀ σ B L M : ℝ) : Prop where
  shifts : ShiftBound s H₀ L
  coprime : RelativelyPrime P s
  interval : exp (σ*L) ≤ (N:ℝ)
  bounded : BoundedValues P s (conditioned P s N (frozen L M) v) L B
  cutoff : 3/2 ≤ cutAt (exp L) M
  size : (cost (frozen L M) v:ℝ) ≤ exp (σ*L/100)
  possible : ∀ p ∈ frozen L M, 0 < exactMass P s p (v p)

/-- The finite constants and arithmetic input recovered from the fixed family. -/
structure Calibrated (P : ι → ℤ[X]) (s : ι → ℤ) (v : ℕ → ι → ℕ) (N K : ℕ)
    (σ B L M C A F : ℝ) : Prop where
  sample : Prescription P s (frozen L M) v N C σ L K (sieveParam L M)
  rates : RateError P B F
  size : 32 ≤ M
  carrier : ∃ d : ℕ, Carrier P s d ∧ log d ≤ A * L

theorem uniform_setting [o : LinearOrder ι] (hP : Family P) (hH : 0 ≤ H₀) (hσ : 0 < σ)
    (hB : 1 ≤ B) :
    ∃ (C A F : ℝ) (K : ℕ) (T : ℝ), 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {s v N M}, Setting P s v N H₀ σ B L M → T ≤ M →
        Calibrated P s v N K σ B L M C A F := by
  obtain ⟨C,K,hs⟩ := scale_eventually hP hσ
  obtain ⟨F,hF⟩ := hP.rates hB
  obtain ⟨A,hA,h⟩ := polynomial_carrier hP hH
  refine ⟨C,A,F,K,startTime C σ,hA,?_⟩
  filter_upwards [hs] with L hl
  intro s v N M H hm
  obtain ⟨hm,hu⟩ := max_le_iff.mp hm
  refine ⟨hl.freeze H.interval hm (by nlinarith) H.cutoff H.size H.possible,hF,hm,?_⟩
  exact h (by linarith [hl.length]) H.shifts H.coprime

/-- Equation (weightedtv), uniformly on all translates of the integer grid.
The test function is arbitrary on the actual finite sample. -/
theorem weightedtv [o : LinearOrder ι] (hP : Family P) (hH : 0 ≤ H₀) (hσ : 0 < σ)
    (hB : 1 ≤ B) :
    ∃ (Q T : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {s v N M}, Setting P s v N H₀ σ B L M → T ≤ M →
      ∀ {n₀ : ℕ} {α : ℝ} {S : Finset ℕ}, 0 ≤ α → α ≤ 1 → (n₀:ℝ)+α ≤ M →
      S ⊆ Icc 1 n₀ → ∀ (m : ι → Bool) (f : ℕ → ℂ),
        (∀ x ∈ conditioned P s N (frozen L M) v, ‖f x‖ ≤ 1) →
        ∑ j ∈ S, variationNorm
          (weightedError P s (conditioned P s N (frozen L M) v) L B α m f j)^2 / (j:ℝ) ≤ Q := by
  obtain ⟨C,A,F,K,T,ha,hu⟩ := uniform_setting hP hH hσ hB
  let a₀ := max 16 ⌈2*(F+slopeCeiling P)⌉₊
  let h₀ := ⌈1+3*(F+slopeCeiling P)⌉₊
  refine ⟨variationCost P C σ B F A a₀ h₀,T,?_⟩
  filter_upwards [hu] with L hl
  intro s v N M H hm n₀ α S hα hα' hn hj m f hf
  have hc := hl H hm
  obtain ⟨d,hd,hr⟩ := hc.carrier
  exact hc.sample.weightedtv_aux H.bounded hc.size H.cutoff hd ha hr hc.rates hα hα' hn m
    (le_max_left ..) ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)))
    (Nat.le_ceil _) hj f hf

end
end
end PolynomialVisits.Valuations
