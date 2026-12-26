module

public import PolynomialVisits.ProductUniform
public import PolynomialVisits.ProjectedError
public import PolynomialVisits.IntegerTransfer
public import PolynomialVisits.PoissonApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent arithmetic samples with finitely many unrelated polynomial families -/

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

structure Constants (I : Type*) where
  roots : I → ℝ
  carriers : I → ℝ
  rates : I → ℝ
  small : I → ℕ

variable {c : Constants I}

def Samples (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (v₀ : ∀ i, ℕ → J i → ℕ)
    (N : I → ℕ) (H σ B L M : ℝ) :=
  ∀ i, Setting (P i) (s i) (v₀ i) (N i) H σ B L M

structure Prepared (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (v₀ : ∀ i, ℕ → J i → ℕ)
    (N : I → ℕ) (H σ B L M : ℝ) (c : Constants I) : Prop where
  samples : Samples P s v₀ N H σ B L M
  constants : ∀ i, 0 ≤ c.carriers i
  data : ∀ i, Calibrated (P i) (s i) (v₀ i) (N i) (c.small i)
    σ B L M (c.roots i) (c.carriers i) (c.rates i)
  sigma : 0 < σ
  base : 1 ≤ B
  length : 1 ≤ L

theorem prepare [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H)
    (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ (c : Constants I) (T : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
        Prepared P s v₀ N H σ B L M c := by
  choose C D F K T ha hu using fun i ↦ uniform_setting (hP i) hH hσ hB
  refine ⟨⟨C,D,F,K⟩,∑ i, |T i|,?_⟩
  filter_upwards [eventually_all.mpr hu,eventually_ge_atTop (1:ℝ)] with L hl hL
  intro s v₀ N M he hm
  refine ⟨he,ha,fun i ↦ hl i (he i) (le_trans ?_ hm),hσ,hB,hL⟩
  exact (le_abs_self _).trans (single_le_sum (f := fun i ↦ |T i|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ i))

def cell {ι : Type*} [Fintype ι] (P : ι → ℤ[X]) (s : ι → ℤ) (v₀ : ℕ → ι → ℕ)
    (N : ℕ) (L M : ℝ) := conditioned P s N (frozen L M) v₀

def eligible (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (A L t : ℝ) :=
  ∀ i, goodTime (P i) (s i) A L t

def grid (S : Finset ℕ) (n : ℕ) (M α : ℝ) :=
  0 ≤ α ∧ α ≤ 1 ∧ (n:ℝ)+α ≤ M ∧ S ⊆ Icc 1 n

def admissible (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (S : Finset ℕ) (A L α : ℝ) :=
  ∀ j ∈ S, eligible P s A L (j+α)

end
end
end PolynomialVisits.Blocks
