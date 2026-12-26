module

public import PolynomialVisits.BlockProcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous independent increments and a single shift on the whole grid -/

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

variable [Nonempty I]

def rate (J : I → Type*) [∀ i, Fintype (J i)] (σ B : ℝ) :=
  commonRate fun i ↦ tailRate (J i) σ B

def cost (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B A : ℝ) :=
  ∑ i, |penalty J c σ B A i|

include D in
theorem Prepared.approximation (A : ℝ) :
    Approximation P s v₀ N L M B A (rate J σ B) (cost J c σ B A) (allowance P c)
      (errors J c σ B A) G := by
  let X := fun i (t : ℝ) ↦ poissonAt (ι := J i) (W := observed L M B) L t
  let E := fun i t ↦ {z : Source J L M B i | missed (P i) (s i) L M t z}
  have hw (i : I) := D.single G A i
  have hd (i : I) := tailRate_pos (J i) D.sigma D.base
  have hL := zero_lt_one.trans_le D.length
  refine ⟨G.uniform,fun t ht ↦ ?_,fun n u w h ↦ ?_,fun t ht ↦ ?_,fun m x ↦ ?_,
    fun _ ht ↦ exact_at_time hL ht,fun t ht hh ↦ ?_,fun α S hα hs ↦ ?_⟩
  · exact merge_law (μ := G.law) (X := fun i ↦ X i t)
      (ν := fun i b ↦ poissonMeasure (modelRate (P i b) (exp L) B t))
      (fun i ↦ (hw i).process t ht)
  · exact merge_increments (μ := G.law) (X := fun i (k : Fin n) z ↦ X i (w k) z - X i (u k) z)
      (fun i ↦ (hw i).increments n u w h)
  · have hh (i : I) := (hw i).rates t ht
    refine ⟨ht.1,allowance_nonneg ..,fun p ↦ (hh p.1).slope p.2,
      fun p ↦ ((hh p.1).bound p.2).trans (ceiling_le P p.1),fun p ↦ ?_⟩
    exact ((hh p.1).close p.2).trans ((le_add_of_nonneg_right
      (zero_le_one.trans (one_le_ceiling (P p.1)))).trans (allowance_le P c p.1))
  · exact joint_point (μ := G.law) hd
      (X := fun i ↦ shift (W := observed L M B) (P i) (s i) L M (m i))
      (Q := penalty J c σ B A) (fun i ↦ (hw i).shiftlaw (m i)) x
  · exact joint_large (μ := G.law) hd (Q := penalty J c σ B A) (E := fun i ↦ E i t)
      hL (zero_le_one.trans ht.1) (fun i ↦ (hw i).large t ht hh)
  · exact joint_sqrt (μ := G.law)
      (Q := fun i ↦ shiftCost (J i) (c.roots i) σ B (max (c.carriers i) A))
      (E := fun i j ↦ E i (j+α)) (fun i ↦ (hw i).shifterr α S hα
        (fun j hj ↦ ⟨(hs j hj).1,(hs j hj).2.1,(hs j hj).2.2 i⟩))

/-- Lemma 5.1. The very same coupling works simultaneously for the full
family of real cutoffs and all choices of counting conventions. -/
theorem poisson_approximation [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (A : ℝ) :
    ∃ d Q F D T : ℝ, 0 < d ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
      ∃ (G : Coupling P s v₀ N L M B), Approximation P s v₀ N L M B A d Q F D G := by
  obtain ⟨c,T,hc⟩ := prepare hP hH hσ hB
  refine ⟨rate J σ B,cost J c σ B A,allowance P c,errors J c σ B A,T,
    common_pos _ (fun i ↦ tailRate_pos (J i) hσ hB),?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hs ht
  obtain ⟨G'⟩ := (h hs ht).coupling
  exact ⟨G',(h hs ht).approximation G' A⟩

end
end
end PolynomialVisits.Blocks
