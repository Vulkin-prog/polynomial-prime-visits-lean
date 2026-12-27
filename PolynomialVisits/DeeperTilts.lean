module

public import PolynomialVisits.ProductMeans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A row-by-row exponential margin for arithmetic large deviations -/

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

variable {R δ x₀ D₀ ρ w q u₀ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ}
  {r : ∀ i, PolynomialVisits.Row (J i)}
  {l : ∀ i, Fin (r i).d → J i → ℤ}
  {p₀ : ℕ}

variable (hI : Inside L t (joinBlocks m) θ R δ)
  (ht : threshold J c σ B R δ ≤ t) (ht' : t ≤ M)
  (hx : 0 ≤ x₀) (hx' : x₀ ≤ t^2)
  (hY : Inside L t (joinBlocks m) (angle φ y) R δ)

def amplification (ι : Type*) [Fintype ι] (σ B : ℝ) :=
  max 1 (4 * Fintype.card ι * B / σ)

theorem one_amplification (ι : Type*) [Fintype ι] (σ B : ℝ) : 1 ≤ amplification ι σ B :=
  le_max_left ..

theorem enough (ι : Type*) [Fintype ι] (hσ : 0 < σ) (B : ℝ) :
    4 * Fintype.card ι * B ≤ σ * amplification ι σ B := by
  rw [mul_comm σ,←div_le_iff₀ hσ]
  exact le_max_right ..

structure Deeper (L t σ B : ℝ) (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ)
    (R δ A q ρ : ℝ) : Prop where
  room : Inside L t (joinBlocks m) θ R δ
  power : 1 < q
  scale : Inside L t (joinBlocks m) (q • θ) (q * R) δ
  price : ∀ i, amplification (J i) σ B * lambdaPlus (m i) (sectionAt (q • θ) i) ≤ A
  slack : ρ < 1
  bound : ∀ p ∈ observed L t B, exp A / p ≤ ρ

variable (hQ : Deeper L t σ B m θ R δ A q ρ)
  (hU : Deeper L t σ B m (angle φ y) R δ A q ρ)

def phase (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) (b : Bool) (z : Plans J L M B) :=
  toRealVec (joinBlocks fun i ↦ planCount P s L M B t m b i (z i)) ⬝ᵥ θ

def centeredPhase (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) (b : Bool) (z : Plans J L M B) :=
  phase P s L M B t m θ b z - fullK P s L M B t m θ

def momentFee (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I)
    (σ B R δ A q ρ : ℝ) :=
  ∑ i, bothCosts (c.roots i) A (amplification (J i) σ B * (q * R)) ρ B (q * R) δ

def recenterFee (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I)
    (σ B R δ A q ρ : ℝ) :=
  momentFee J c σ B R δ A q ρ + q * (∑ i, baseCost (c.roots i) R * c.roots i * (8*B+12))

theorem phase_sum (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (t : ℝ) (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) (b : Bool) (z : Plans J L M B) :
    phase P s L M B t m θ b z =
      ∑ i, potential L t (m i) (sectionAt θ i) (planArray P s L M B b i (z i)) := by
  rw [phase,dotProduct,Fintype.sum_sigma]
  rfl

theorem phase_smul (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (t q : ℝ) (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) (b : Bool) (z : Plans J L M B) :
    phase P s L M B t m (q • θ) b z = q * phase P s L M B t m θ b z := by
  simp only [phase,dotProduct_smul,smul_eq_mul]

include D hQ ht ht' in
theorem Prepared.power_mean (b : Bool) :
    Moment G.coupled (fun z ↦ exp (q * phase P s L M B t m θ b z))
      (exp (momentFee J c σ B R δ A q ρ * t)) := by
  have ht₀ := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  let f (i : I) (z : Pair J L M B i) :=
    exp (potential L t (m i) (sectionAt (q • θ) i) (planArray P s L M B b i z))
  simp only [←phase_smul]
  simp only [phase_sum,exp_sum,momentFee,sum_mul]
  unfold Coupling.coupled
  apply product_mean (f := f) (fun i ↦ (G.plans i).weight) (fun i _ ↦ (exp_pos _).le)
  intro i
  have hr := one_amplification (J i) σ B
  have hi := part_inside hQ.scale i
  obtain ⟨U,he,hu⟩ := (D.data i).sample.both_means (G.plans i) (D.samples i).bounded hi
    D.base (by linarith) ht' hr (enough _ D.sigma B) (hQ.price i)
    (mul_le_mul_of_nonneg_left hi.size (zero_le_one.trans hr)) hQ.slack hQ.bound b
  exact ⟨he.summable,he.tsum_eq.le.trans hu⟩

include D hQ ht ht' in
theorem Prepared.centered_mean (b : Bool) :
    Moment G.coupled (fun z ↦ exp (q * centeredPhase P s L M B t m θ b z))
      (exp (recenterFee J c σ B R δ A q ρ * t)) := by
  have hl := D.cumulant_lower hQ.room ht ht'
  rw [recenterFee,add_mul,add_comm,exp_add]
  refine (D.power_mean G ht ht' hQ b).dominate G.coupled_weight
    (fun z ↦ (exp_pos _).le) (exp_pos _) fun z ↦ ?_
  rw [←exp_add,exp_le_exp,centeredPhase]
  linarith only [mul_le_mul_of_nonneg_left hl (zero_le_one.trans hQ.power.le)]

end Blocks

end
end
end PolynomialVisits
