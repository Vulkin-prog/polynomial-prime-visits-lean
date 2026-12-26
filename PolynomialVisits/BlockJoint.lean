module

public import PolynomialVisits.BlockConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The joint Poisson approximation on the common translated grid -/

namespace PolynomialVisits.Blocks
open Finset Filter Real Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
  (hg : grid S n M α) (he : admissible P s S A L α)
variable (G : Coupling P s v₀ N L M B)

def slopes (P : ∀ i, J i → ℤ[X]) := joinBlocks (fun i ↦ multiplicity (P i))

def rates (P : ∀ i, J i → ℤ[X]) (L B α : ℝ) :=
  joinBlocks (fun i ↦ ratesAt (P i) (exp L) B α)

def arrivals (J : I → Type*) (L M B α : ℝ) :=
  joinProcess (fun i ↦ ticks (ι := J i) (W := observed L M B) L α)

def offsets (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (L M B : ℝ) (m : ∀ i, J i → Bool) :=
  joinShift (fun i ↦ shift (W := observed L M B) (P i) (s i) L M (m i))

include D hg in
theorem Prepared.observations :
    Observations G.measure (rates P L B α) (arrivals J L M B α) 1 n S
      (slopes P) (ceiling P) (allowance P c) := by
  exact product_observations (μ := G.law)
    (fun i ↦ (D.data i).sample.observations (G.counts i) (D.samples i).cutoff
      (D.data i).rates hg.1 hg.2.1 hg.2.2.1 le_rfl hg.2.2.2)
    le_rfl hg.2.2.2 (allowance_nonneg ..) (ceiling_le P) (allowance_le P c)

include D hg he in
theorem Prepared.joint (m : ∀ i, J i → Bool)
    (hs : S ⊆ Icc (start P c σ B) n) :
    Joint G.measure (rates P L B α) (arrivals J L M B α) (offsets P s L M B m)
      (actuals P s L M B α m) (start P c σ B) n (stride P c) S (1/8)
      (ceiling P + allowance P c) (moment J c σ B) (errors J c σ B A) := by
  have ha := long_start P c σ B
  refine product_joint (μ := G.law)
    (B := fun i ↦ slopeCeiling (P i) + (c.rates i + slopeCeiling (P i)))
    (C := fun i ↦ momentCost (J i) (c.roots i) σ B)
    (D := fun i ↦ shiftCost (J i) (c.roots i) σ B (max (c.carriers i) A))
    (r := fun i ↦ ratesAt (P i) (exp L) B α)
    (N := fun i ↦ ticks (ι := J i) (W := observed L M B) L α)
    (Z := fun i ↦ shiftedZ (W := observed L M B) (P i) (s i) L α (m i))
    (U := fun i ↦ shift (W := observed L M B) (P i) (s i) L M (m i))
    (fun i ↦ ?_) (by omega) hs (by norm_num) (fun j hj ↦ ?_)
    (by linarith [ceiling_ge P,allowance_nonneg P c])
    (fun i ↦ add_le_add (ceiling_le P i) (allowance_le P c i))
  · obtain ⟨d,hd,hr,hw⟩ := D.carrier A i
    exact (D.data i).sample.joint (G.counts i) (D.samples i).bounded (D.data i).size
      (D.samples i).cutoff hd ((D.constants i).trans (le_max_left ..)) hr (D.data i).rates
      hg.1 hg.2.1 hg.2.2.1 (m i) (by omega) (start_rate P c σ B i) (stride_rate P c i)
      hs (fun j hj ↦ hw _ (he j hj i))
  · have hh : (64:ℝ) ≤ j := by exact_mod_cast ha.trans (mem_Icc.mp (hs hj)).1
    linarith

end
end
end PolynomialVisits.Blocks
