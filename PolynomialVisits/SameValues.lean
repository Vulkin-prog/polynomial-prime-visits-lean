module

public import PolynomialVisits.PairedEstimate
public import PolynomialVisits.PairWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two count coordinates in one or several independent samples -/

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

open Signs
variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {u v : Σ i, J i} {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}
  {Z : Finset (I → ℕ)} {f W : (I → ℕ) → ℂ}
  {U V : ℕ → (I → ℕ) → ℕ} {a₁ a₂ : ℕ → (I → ℕ) → Bool}
  {Q R b : ℝ}

theorem LocalOn.pair (h : LocalOn P s Z L B 0 m (subtractAt u v) S Q R)
    (hP : ∀ i, Family (P i)) (huv : u ≠ v)
    (hu : slopes P u = b) (hv : slopes P v = b)
    (hf : ∀ a ∈ Z, ‖f a‖ ≤ 1) (hw : ∀ a ∈ Z, ‖W a‖ ≤ 1)
    (hc : Paired Z W f U V a₁ a₂ S) (he : ∀ j ∈ S, 0 < j)
    (hy : ∀ j ∈ S, ∀ z ∈ Z,
      (vectors P s L B j m z u = vectors P s L B j m z v ↔ U j z = V j z)) :
    CollisionTest Z W f U V a₁ a₂ S b (2*R) := by
  have hb : ∀ i, 1 ≤ slopes P i := fun i ↦ (hP i.1).positive i.2
  have hh := h.fixed (diffusion_pos (subtract_onto huv) hb) (test_le hw hf) he 0
  refine le_trans (le_of_eq (sum_congr rfl fun j hj ↦ ?_)) hh
  have ha := collision_profile huv hu hv j
  rw [gapTest,Fintype.card_unit,atomScale,pow_one,ha,test_mean,add_zero,collision]
  congr 5
  unfold sampleMean
  congr 1
  refine sum_congr rfl fun z hz ↦ ?_
  simpa only [subtract_zero,hy j hj z hz] using (hc.event hj hz).symm

end Blocks

end
end
end PolynomialVisits
