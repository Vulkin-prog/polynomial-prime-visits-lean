module

public import PolynomialVisits.BlockRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two summable Stein discrepancies after mixing the arithmetic blocks -/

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
variable [DecidableEq I] [∀ i, DecidableEq (J i)]
variable {l : κ → (Σ i, J i) → ℤ}
    (hφ : Function.Surjective φ) (hl : Lifts φ l)
    (hκ : 0 < Fintype.card κ)
    (ht : 1 ≤ t) (ht' : t ≤ M)
variable {K R : ℝ} (hk : 0 ≤ K) (hp : PeakBound P H σ B c φ K)
    (hq : PoissonBounds φ (ceiling P) (allowance P c) R)

def rateFourth (P : ∀ i, J i → ℤ[X]) (c : Constants I) (σ B : ℝ) :=
  fourthPrice (Fintype.card (Σ i, J i)) (center J c σ B) (fourthCost P c σ B)

def differenceCost (P : ∀ i, J i → ℤ[X]) (κ : Type*) [Fintype κ] (c : Constants I) (σ B A K R : ℝ) :=
  withStart (Fintype.card κ) (start P c σ B) 4 (deltaPrice (Fintype.card (Σ i, J i)) (stride P c) (1/8)
    (ceiling P + allowance P c) (moment J c σ B) (errors J c σ B A)
    (allowance P c) K R (rateFourth P c σ B))

def steinCost (P : ∀ i, J i → ℤ[X]) (κ : Type*) [Fintype κ] (c : Constants I) (σ B A K R : ℝ) :=
  withStart (Fintype.card κ) (start P c σ B) (ceiling P + window P c σ B + 1)
    (steinPrice (Fintype.card (Σ i, J i)) (stride P c) (1/8)
      (ceiling P + allowance P c) (moment J c σ B) (errors J c σ B A)
      (allowance P c) K R (rateFourth P c σ B))

include D hg hq in
theorem Prepared.stein_data (m : ∀ i, J i → Bool) :
    SteinInputs G.measure (rates P L B α) (targets P)
      (actuals P s L M B α m) S φ (atomScale (Fintype.card κ)) R (rateFourth P c σ B) := by
  have hh := D.law_matched hg G m
  refine ⟨fun j _ ↦ Eventually.of_forall (pos_all P s L M B α m j),
    fun j h ↦ (hh j h).toMassOne,fun j h ↦ ?_,fun j h ↦ hq.peak (D.target hg h)⟩
  refine Fourth.shift (m := fun i ↦ (means P s v₀ N L M B α m j i:ℝ))
    (hh j h).toMassOne ?_ (D.target hg h).start (D.means_close hg m h)
  rw [D.law hg G m h]
  exact D.fourth hg m h

include D hg he hp hk hq in
theorem Prepared.stein_comparison (m : ∀ i, J i → Bool) {F₁ : (∀ i, Source J L M B i) → ℂ}
    (hF : UnitTest G.measure F₁) (i : Σ i, J i) :
    let Z := actuals P s L M B α m
    let Δ := fun j ↦ delta i (deviation G.measure Z (targets P) F₁ j)
    let D' := fun j ↦ stein i (targets P j i) (weightedLaw G.measure F₁ (Z j))
    (∀ j ∈ S, Summable (Δ j) ∧ Summable (D' j)) ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (Δ j)) ≤
      differenceCost P κ c σ B A K R ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (D' j)) ≤
      steinCost P κ c σ B A K R := by
  let T := late S (start P c σ B)
  have hT : T ⊆ S := late_subset
  have ht := hg.smaller hT
  have hr : T ⊆ Icc (start P c σ B) n := fun j h ↦
    mem_Icc.mpr ⟨(mem_filter.mp h).2,(mem_Icc.mp (hg.2.2.2 (hT h))).2⟩
  have ho := D.observations ht G
  have hu := D.joint ht (A := A) (fun j h ↦ he j (hT h)) G m hr
  have hx := hq.atoms ho.linear hk (D.grid_peak ht G hp m)
  have hi := D.stein_data ht G hq m
  have hn := D.near ht (long_start P c σ B) hr
  have hf : 0 ≤ rateFourth P c σ B := by unfold rateFourth fourthPrice fourthCost; positivity
  exact stein_all hu hx hn hi hf hT early_subset
    (fun j _ ↦ Eventually.of_forall (pos_all P s L M B α m j))
    (fun _ _ ↦ Measurable.of_discrete)
    (fun j h ↦ D.law_matched hg G m j (mem_sdiff.mp h).1)
    (fun j h ↦ D.ratio hg m j (mem_sdiff.mp h).1) hF i

end
end
end PolynomialVisits.Blocks
