module

public import PolynomialVisits.BlockJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The maximal atom in any dimension for all independent arithmetic blocks -/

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
variable [DecidableEq κ] {l : κ → (Σ i, J i) → ℤ}
    (hφ : Function.Surjective φ) (hl : Lifts φ l)
    (hκ : 0 < Fintype.card κ)
    (ht : 1 ≤ t) (ht' : t ≤ M)

def peakTimeLaw (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (L M B t : ℝ) (m : ∀ i, J i → Bool) :=
  joinActual (fun i ↦ fun _ ↦ actual (W := observed L M B) (P i) (s i) L t (m i)) 0

def PeakBound (P : ∀ i, J i → ℤ[X]) (H σ B : ℝ) (c : Constants I)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (K : ℝ) :=
  ∀ {s v₀ N L M}, Prepared P s v₀ N H σ B L M c →
    ∀ (G : Coupling P s v₀ N L M B) (m : ∀ i, J i → Bool) {t : ℝ},
      1 ≤ t → t ≤ M → ∀ k, √t ^ Fintype.card κ *
        G.measure.real {z | φ (peakTimeLaw P s L M B t m z) = k} ≤ K

include hφ in
omit [DecidableEq κ] in
theorem peak_bound (H σ B : ℝ) (c : Constants I) (P₀ : ∀ i, J i → ℤ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ PeakBound P₀ H σ B c φ K := by
  obtain ⟨r,hr⟩ := projection_scheme.{u,u,v,w} hφ
  choose v₁ hv using fun i ↦ lifts_of_surjective (r i).onto
  let a := fun i ↦ peakCost (v₁ i) (c.roots i) σ (c.carriers i) B (c.rates i)
  have ha (i : I) : 0 ≤ a i := peakCost_nonneg ..
  refine ⟨∏ i, a i,prod_nonneg (fun _ _ ↦ ha _),?_⟩
  intro s v₀ N L M D G m t ht ht' k
  let X := fun i ↦ actual (W := observed L M B) (P₀ i) (s i) L t (m i)
  have he (i) (y) : √t ^ (r i).d *
      (G.law i).real {b | b ∈ Set.univ ∧ (r i).map (X i b) = y} ≤ a i := by
    obtain ⟨d,hd,hd'⟩ := (D.data i).carrier
    have hh := (D.data i).sample.actual_peak (D.samples i).bounded (D.data i).rates hd
      (D.constants i) hd' (D.samples i).cutoff (hv i) ht' (m i) y
    rw [Fintype.card_fin] at hh
    simp only [Set.mem_univ,true_and]
    exact (le_of_eq (congrArg (fun q : ℝ ↦ √t ^ (r i).d * q)
      ((G.counts i).projected_eq (φ := (r i).map) ht' (D.data i).sample.regime.length (m i) y))).trans hh
  have hh := hr G.law X (fun _ ↦ Set.univ) (one_le_sqrt.mpr ht) ha he k
  simp at hh
  exact hh

variable {K : ℝ}

include D hg in
omit [DecidableEq I] [DecidableEq κ] [∀ i, DecidableEq (J i)] in
theorem Prepared.grid_peak (hp : PeakBound P H σ B c φ K)
    (m : ∀ i, J i → Bool) (j : ℕ) (hj : j ∈ S) (k : κ → ℤ) :
    atomScale (Fintype.card κ) j *
      G.measure.real {z | φ (actuals P s L M B α m j z) = k} ≤ K := by
  have hw := mem_Icc.mp (hg.2.2.2 hj)
  have hh := hp D G m (le_add_of_le_of_nonneg
    (by exact_mod_cast hw.1 : 1 ≤ (j:ℝ)) hg.1)
    ((add_le_add_left (Nat.cast_le.mpr hw.2) α).trans hg.2.2.1) k
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sqrt_nonneg (j:ℝ))
    (sqrt_le_sqrt (le_add_of_nonneg_right hg.1)) _) measureReal_nonneg) hh

end
end
end PolynomialVisits.Blocks
