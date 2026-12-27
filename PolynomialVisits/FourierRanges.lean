module

public import PolynomialVisits.SmoothAtoms
public import PolynomialVisits.PoolAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier control for tilted levels and independent-prime increments -/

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
variable [Nonempty I]

variable [DecidableEq κ] (hl : Lifts φ l)

include hl in
theorem Pools.control (Q : Pools P s L t m θ T c R δ τ costs w₀)
    (hT : T ⊆ observed L M B) (hw : w₀ ≤ driftScale τ) :
    FourierControl (massProduct (G.tilt t m θ false)) (sliceLevel L M B t m φ hT)
      (realImage φ (shifted P θ)) (diffusion φ (shifted P θ))
      τ (jointDecay J c R δ l) (totalNoise J c R δ costs (columnBudget φ)) w₀ := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have ht := (Q.pool i₀).duration
  have ha := (Q.pool i₀).multiplier
  have hd := commonDamping_pos J c R (Q.pool i₀).room.slack
    (fun i ↦ (Q.pool i).roots.pos)
  refine ⟨weight_product (fun i ↦ (G.plans i).bias_weight (Q.pool i).roots (Q.pool i).room),
    ht,mul_pos (div_pos hd (by norm_num)) (decayRate_pos _),totalNoise_nonneg ..,
    ha,(pow_le_pow_left₀ (zero_le_one.trans ha) hw 2).trans (driftScale_square ht),?_,?_⟩
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext a b
    simp only [Matrix.transpose_apply,diffusion,Matrix.of_apply]
    exact sum_congr rfl fun _ _ ↦ by ring
  · intro y hy
    refine ⟨_,Q.drift φ y,?_⟩
    rw [phaseAt,Q.character G]
    exact Q.normal hl hy

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] [Fintype I] [∀ i, Fintype (J i)] in
theorem shifted_zero (P : ∀ i, J i → ℤ[X]) : shifted P 0 = slopes P := by
  ext i
  simp [shifted]

include hl D in
theorem Prepared.saddle_control (ht : poolClock J c B 0 ≤ t) (ht' : t ≤ M)
    (hI : Inside L t (joinBlocks m) θ R δ) :
    FourierControl (massProduct (G.tilt t m θ false)) (planLevel P s L M B t m φ false)
      (realImage φ (shifted P θ)) (diffusion φ (shifted P θ)) t
      (jointDecay J c R δ l) (totalNoise J c R δ (rowPrice c B 0) (columnBudget φ))
      (driftScale t) := by
  have hh := (D.saddle_pool ht ht' hI).control G hl
    (observed_mono (zero_lt_one.trans_le D.length) ht') le_rfl
  rwa [slice_eq (P := P) (s := s)] at hh

include hl D in
theorem Prepared.covered_control (ht : poolClock J c B A ≤ t) (ht' : t ≤ M)
    (hc : Covered P s (observed L t B) A) (m : ∀ i, J i → Bool) :
    FourierControl G.coupled (planLevel P s L M B t m φ false)
      (realImage φ (slopes P)) (diffusion φ (slopes P)) t
      (jointDecay J c 0 (1/4) l) (totalNoise J c 0 (1/4) (rowPrice c B A) (columnBudget φ)) 1 := by
  have hh := (D.covered_pool ht ht' (inside_zero L t (joinBlocks m)) hc).control G hl
    (observed_mono (zero_lt_one.trans_le D.length) ht')
    (driftScale_one ((poolClock_one ..).trans ht))
  rwa [slice_eq (P := P) (s := s),D.tilt_zero,shifted_zero] at hh

include hl D in
theorem Prepared.increment_control {u : ℝ} (hu : 1 ≤ u) (ht : poolClock J c B A ≤ t-u)
    (ht' : t ≤ M) (hc : Covered P s (observed L t B \ observed L u B) A)
    (m : ∀ i, J i → Bool) :
    FourierControl G.coupled
      (fun z ↦ planLevel P s L M B t m φ false z - planLevel P s L M B u m φ false z)
      (realImage φ (slopes P)) (diffusion φ (slopes P)) (t-u)
      (jointDecay J c 0 (1/4) l) (totalNoise J c 0 (1/4) (rowPrice c B A) (columnBudget φ)) 1 := by
  have hL := zero_lt_one.trans_le D.length
  have hτ := (poolClock_one ..).trans ht
  have h₀ := observed_mono (B := B) hL (by linarith : u ≤ t)
  have he := observed_mono (B := B) hL ht'
  have hh := (D.increment_pool hu ht ht' (inside_zero L t (joinBlocks m)) hc).control G hl
    (sdiff_subset.trans he) (driftScale_one hτ)
  rw [D.tilt_zero,shifted_zero] at hh
  exact (funext (slice_diff (P := P) (s := s) h₀ he m φ)) ▸ hh

end Blocks

end
end
end PolynomialVisits
