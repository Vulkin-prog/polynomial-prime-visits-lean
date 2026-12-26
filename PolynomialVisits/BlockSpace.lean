module

public import PolynomialVisits.BlockData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product coupling and the law on the tuple of integers -/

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

abbrev Source (J : I → Type*) (L M B : ℝ) (i : I) := Space (J i) (observed L M B)

structure Coupling (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (v₀ : ∀ i, ℕ → J i → ℕ)
    (N : I → ℕ) (L M B : ℝ) where
  plans : ∀ i, Valuations.Matched (P i) (s i) (cell (P i) (s i) (v₀ i) (N i) L M)
    (observed L M B)
  counts : ∀ i, WithCounts (plans i)

include D in
omit [Fintype I] in
theorem Prepared.coupling : Nonempty (Coupling P s v₀ N L M B) := by
  choose R h using fun i ↦ (D.data i).sample.construct B
  exact ⟨⟨R,fun i ↦ (h i).some⟩⟩

variable (G : Coupling P s v₀ N L M B)

def Coupling.law (i : I) : Measure (Source J L M B i) := (G.counts i).measure
def Coupling.measure : Measure (∀ i, Source J L M B i) := Measure.pi G.law

instance (i : I) : IsProbabilityMeasure (G.law i) := by unfold Coupling.law;infer_instance
instance : IsProbabilityMeasure G.measure := by unfold Coupling.measure;infer_instance
def cells (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (v₀ : ∀ i, ℕ → J i → ℕ)
    (N : I → ℕ) (L M : ℝ) :=
  Fintype.piFinset (fun i ↦ cell (P i) (s i) (v₀ i) (N i) L M)

def integers (z : ∀ i, Source J L M B i) (i : I) := (z i).1.1

theorem Coupling.uniform :
    Equiprobable G.measure integers (cells P s v₀ N L M) := by
  refine tuple_equiprobable (μ := G.law)
    (Y := fun i z ↦ z.1.1) (e := fun i ↦ cell (P i) (s i) (v₀ i) (N i) L M)
    (fun i ↦ ⟨(G.counts i).sample_ae,fun x hx ↦ ?_⟩)
  have he := ((G.counts i).sample_prob (fun y ↦ y = x)).trans (point_prob _ x)
  exact he.trans (by simp [Valuations.uniform,flag,hx])

def vectors (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L B t : ℝ)
    (m : ∀ i, J i → Bool) (x : I → ℕ) :=
  joinBlocks (fun i ↦ vector (P i) (s i) L B t (m i) (x i))

def actuals (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B α : ℝ)
    (m : ∀ i, J i → Bool) :=
  joinActual (fun i ↦ shiftedZ (W := observed L M B) (P i) (s i) L α (m i))

omit [Fintype I] [∀ i, Fintype (J i)] in
theorem actuals_eq (hL : 0 < L) (ht : (j:ℝ)+α ≤ M)
    (m : ∀ i, J i → Bool) (z : ∀ i, Source J L M B i) :
    actuals P s L M B α m j z = vectors P s L B (j+α) m (integers z) := by
  funext p
  exact congrFun (readCounts_eq (B := B) hL ht (P p.1) (s p.1) (m p.1) (integers z p.1)) p.2

end
end
end PolynomialVisits.Blocks
