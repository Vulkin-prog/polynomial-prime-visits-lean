module

public import PolynomialVisits.BlockMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean rates and fourth central moments on products of conditioned sets -/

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

def rawLaw (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (v₀ : ∀ i, ℕ → J i → ℕ) (N : I → ℕ) (L M B α : ℝ)
    (m : ∀ i, J i → Bool) (j : ℕ) :=
  bundle (fun i ↦ gridFreq (P i) (s i) (cell (P i) (s i) (v₀ i) (N i) L M) L B α (m i) j)

def means (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (v₀ : ∀ i, ℕ → J i → ℕ) (N : I → ℕ) (L M B α : ℝ)
    (m : ∀ i, J i → Bool) (j : ℕ) :=
  joinBlocks (fun i ↦ gridMean (P i) (s i) (cell (P i) (s i) (v₀ i) (N i) L M) L B α (m i) j)

def center (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B : ℝ) :=
  ∑ i, |centerCost (J i) (c.roots i) σ B|

def fourthCost (P : ∀ i, J i → ℤ[X]) (c : Constants I) (σ B : ℝ) :=
  Fintype.card I * ∑ i, 4*|actualFourth (P i) (c.roots i) σ B (c.rates i)|

include D hg in
theorem Prepared.law (m : ∀ i, J i → Bool) (hj : j ∈ S) :
    lawGrid G.measure (actuals P s L M B α m j) = rawLaw P s v₀ N L M B α m j := by
  refine (bundle_law G.law (fun i ↦ shiftedZ (W := observed L M B) (P i) (s i) L α (m i)) j).trans ?_
  refine congrArg bundle (funext fun i ↦ ?_)
  exact (G.counts i).lawGrid_eq (zero_lt_one.trans_le D.length) (hg.time hj) (m i)

include D in
theorem Prepared.matched (m : ∀ i, J i → Bool) (j : ℕ) :
    PolynomialVisits.Matched (rawLaw P s v₀ N L M B α m j) (means P s v₀ N L M B α m j) :=
  bundle_matched fun i ↦ frequency_matched (P i) (s i) (D.data i).sample.exists_cell L B (j+α) (m i)

include D hg in
theorem Prepared.means_close (m : ∀ i, J i → Bool) (hj : j ∈ S) (p : Σ i, J i) :
    |(means P s v₀ N L M B α m j p:ℝ) - rates P L B α p j| ≤ center J c σ B := by
  have hh := (D.data p.1).sample.mean_rate (D.samples p.1).bounded D.base
    (D.data p.1).size (D.samples p.1).cutoff (hg.time hj) (m p.1) p.2
  exact hh.trans ((le_abs_self _).trans (single_le_sum
    (f := fun i ↦ |centerCost (J i) (c.roots i) σ B|) (fun _ _ ↦ abs_nonneg _) (mem_univ p.1)))

include D hg in
theorem Prepared.fourth (m : ∀ i, J i → Bool) (hj : j ∈ S) :
    Fourth (rawLaw P s v₀ N L M B α m j) (fun p ↦ means P s v₀ N L M B α m j p)
      j (fourthCost P c σ B) := by
  have hh := (mem_Icc.mp (hg.2.2.2 hj)).1
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hh
  exact bundle_fourth (p := fun i ↦ gridFreq (P i) (s i)
      (cell (P i) (s i) (v₀ i) (N i) L M) L B α (m i) j)
    (y := fun i b ↦ gridMean (P i) (s i) (cell (P i) (s i) (v₀ i) (N i) L M)
      L B α (m i) j b)
    (g := fun i ↦ 4*|actualFourth (P i) (c.roots i) σ B (c.rates i)|)
    (fun i ↦ (frequency_matched (P i) (s i) (D.data i).sample.exists_cell L B (j+α)
      (m i)).toMassOne)
    (fun i ↦ arithmetic_fourth_time ((D.data i).sample.frequency_fourth
      (D.samples i).bounded (D.data i).size (D.samples i).cutoff (D.data i).rates
      ⟨le_add_of_le_of_nonneg hj' hg.1,hg.time hj⟩ (m i)) hh hg.1 hg.2.1)

include D hg he in
theorem Prepared.mismatch (m : ∀ i, J i → Bool) :
    ∑ j ∈ S, √(PolynomialVisits.mismatch G.measure (arrivals J L M B α)
      (offsets P s L M B m) (actuals P s L M B α m) j) ≤ errors J c σ B A := by
  let Z := fun i ↦ shiftedZ (W := observed L M B) (P i) (s i) L α (m i)
  let N' := fun i ↦ ticks (ι := J i) (W := observed L M B) L α
  let U := fun i ↦ shift (W := observed L M B) (P i) (s i) L M (m i)
  refine (sum_le_sum (s := S) fun j _ ↦ product_mismatch G.law N' U Z j).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  obtain ⟨d,hd,hr,hw⟩ := D.carrier A i
  exact (D.data i).sample.matched_sum (G.counts i) (D.samples i).bounded D.base
    (D.data i).size (D.samples i).cutoff hd ((D.constants i).trans (le_max_left ..)) hr
    hg.1 (m i) (fun j hj ↦ ⟨le_add_of_le_of_nonneg
      (by exact_mod_cast (mem_Icc.mp (hg.2.2.2 hj)).1) hg.1,hg.time hj,hw _ (he j hj i)⟩)

def identityMap (J : I → Type*) := AddMonoidHom.id ((Σ i, J i) → ℤ)

include D hg in
theorem Prepared.raw_peak {K : ℝ} (hp : PeakBound P H σ B c (identityMap J) K)
    (m : ∀ i, J i → Bool) (j : ℕ) (hj : j ∈ S) (x : (Σ i, J i) → ℕ) :
    lawGrid G.measure (actuals P s L M B α m j) x * (√(j:ℝ))^Fintype.card (Σ i, J i) ≤ K := by
  rw [mul_comm]
  exact D.grid_peak hg G hp m j hj (asInt x)

include D hg in
theorem Prepared.finite_law (m : ∀ i, J i → Bool) (hj : j ∈ S) (x : (Σ i, J i) → ℕ) :
    rawLaw P s v₀ N L M B α m j x = proportion P s (cells P s v₀ N L M)
      L B (j+α) m (identityMap J) (asInt x) := by
  obtain ⟨G'⟩ := D.coupling
  rw [←D.law hg G' m hj]
  exact G'.proportion (φ := identityMap J) (zero_lt_one.trans_le D.length) (hg.time hj) m (asInt x)

end
end
end PolynomialVisits.Blocks
