module

public import PolynomialVisits.EntropyTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform first moment of the discrepancy under both exponential weights -/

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

variable {R δ x₀ D₀ ρ w q u₀ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ}
  {r : ∀ i, PolynomialVisits.Row (J i)}
  {l : ∀ i, Fin (r i).d → J i → ℤ}
  {p₀ : ℕ}

variable (hI : Inside L t (joinBlocks m) θ R δ)
  (ht : threshold J c σ B R δ ≤ t) (ht' : t ≤ M)
  (hx : 0 ≤ x₀) (hx' : x₀ ≤ t^2)
  (hY : Inside L t (joinBlocks m) (angle φ y) R δ)

variable (hQ : Deeper L t σ B m θ R δ A q ρ)
  (hU : Deeper L t σ B m (angle φ y) R δ A q ρ)

variable [Nonempty I]
  (hs : WeightedScheme (Pair J L M B) φ r) (hl : ∀ i, Lifts (r i).map (l i))

variable (h₀ : WeightedScheme (Pair J L M B) (0 : ((Σ i, J i) → ℤ) →+ (Empty → ℤ)) r)

include D hQ in
omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem Prepared.free_nonneg (κ : Type*) [Fintype κ] :
    0 ≤ freePeak (r := r) c l κ σ B R δ A q ρ :=
  add_nonneg (jointPeak_nonneg D.sigma D.base) (D.rare_nonneg hQ _)

include D h₀ hl ht ht' hQ in
theorem Prepared.capped (b : Bool) :
    Moment (massProduct (G.tilt t m θ b)) (fun z ↦ min (totalD P s L M B z) (t^2))
      (truncatedFee (fractionalRate q (jointRate J σ B))
        (freePeak (r := r) c l Empty σ B R δ A q ρ)) := by
  apply (weight_product (D.tilt_weight G hQ.room b)).truncated
    (D.free_nonneg (l := l) hQ Empty)
    (fractionalRate_pos hQ.power (jointRate_pos J D.sigma D.base))
    (discrepancy_nonnegative P s) (sq_nonneg t)
  intro x hx hx'
  have he := D.free_fibre G ht ht' hx hx' hQ h₀ hl b 0
  simpa only [Fintype.card_empty,pow_zero,one_mul,planLevel,AddMonoidHom.zero_apply,true_and]
    using he

def averageFee {r : ∀ i, PolynomialVisits.Row (J i)} (c : Constants I)
    (l : ∀ i, Fin (r i).d → J i → ℤ) (σ B R δ A q ρ : ℝ) :=
  truncatedFee (fractionalRate q (jointRate J σ B))
    (freePeak (r := r) c l Empty σ B R δ A q ρ) + rareFee J c σ B R δ A q ρ 0

include D h₀ hl ht ht' hQ in
theorem Prepared.mean_tilt (b : Bool) :
    Moment (massProduct (G.tilt t m θ b)) (totalD P s L M B)
      (averageFee (r := r) c l σ B R δ A q ρ) := by
  let W := weight_product (D.tilt_weight G hQ.room b)
  let Y := totalD P s L M B
  have hm := D.capped G ht ht' hQ hl h₀ b
  have hf := D.rare_moment G ht ht' (le_refl 0) (sq_nonneg t) hQ b 0
  simp only [pow_zero,one_mul,loss,mul_zero,zero_mul,neg_zero,exp_zero,mul_one] at hf
  refine finite_moment W (discrepancy_nonnegative P s) fun S ↦ ?_
  have hw := hm.finite W (fun z ↦ le_min (discrepancy_nonnegative P s z) (sq_nonneg _)) S
  have hu := hf.finite G.coupled_weight (rarePart_nonneg P s t m θ b) S
  refine le_trans ?_ (add_le_add hw hu)
  rw [←sum_add_distrib]
  refine sum_le_sum fun z _ ↦ ?_
  have hg := G.coupled_weight.pos z
  by_cases h : t^2 ≤ Y z
  · have hh := W.pos z
    refine le_add_of_nonneg_of_le (mul_nonneg hh
      (le_min (discrepancy_nonnegative P s z) (sq_nonneg _))) ?_
    change t^2 ≤ totalD P s L M B z at h
    rw [rarePart,part,ite_eq_left h,G.tilt_formula,mul_assoc,centeredPhase,phase,mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (exp_pos _).le) hg
  rw [min_eq_left (le_of_not_ge h)]
  exact le_add_of_nonneg_right (mul_nonneg hg (rarePart_nonneg ..))

omit [Nonempty I] [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem phase_gap (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (t : ℝ) (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ)
    (z : Plans J L M B) :
    |phase P s L M B t m θ true z - phase P s L M B t m θ false z| ≤
      tiltRadius θ * totalD P s L M B z := by
  rw [phase_sum,phase_sum,←sum_sub_distrib,totalD,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦ ?_)
  refine (potential_gap (P i) (s i) L t (m i) (sectionAt θ i) (z i)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (errorsAt_nonneg P s L M B i (z i))
  rw [tiltRadius,tiltRadius,Fintype.sum_sigma]
  exact single_le_sum (f := fun i ↦ ∑ j : J i, |θ ⟨i,j⟩|)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)

include D h₀ hl ht ht' hQ in
theorem Prepared.log_ratio :
    0 < ∑' z, massProduct (G.tilt t m θ true) z ∧
    |log (∑' z, massProduct (G.tilt t m θ true) z)| ≤
      tiltRadius θ * averageFee (r := r) c l σ B R δ A q ρ := by
  apply (weight_product (D.tilt_weight G hQ.room false)).log_compare
    (weight_product (D.tilt_weight G hQ.room true)) (D.tilted_mass G hQ.room)
    (D.mean_tilt G ht ht' hQ hl h₀ true) (D.mean_tilt G ht ht' hQ hl h₀ false)
    (radius_pos θ) _ (phase_gap P s t m θ)
  intro z
  rw [G.tilt_formula,G.tilt_formula,mul_assoc,←exp_add,phase,phase]
  congr 2
  ring

def transform (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (b : Bool) :=
  ∑' z, G.coupled z * exp (toRealVec (planLevel P s L M B t m φ b z) ⬝ᵥ y)

include D h₀ hl ht ht' hU in
theorem Prepared.log_mgf :
    Summable (fun z ↦ G.coupled z * exp (toRealVec (planLevel P s L M B t m φ true z) ⬝ᵥ y)) ∧
    0 < transform G t m φ y true ∧
    |log (transform G t m φ y true) - fullK P s L M B t m (angle φ y)| ≤
      tiltRadius (angle φ y) * averageFee (r := r) c l σ B R δ A q ρ := by
  have hw := weight_product (D.tilt_weight G hU.room true)
  let k := fullK P s L M B t m (angle φ y)
  have he : HasSum (fun z ↦ G.coupled z *
      exp (toRealVec (planLevel P s L M B t m φ true z) ⬝ᵥ y))
      ((∑' z, massProduct (G.tilt t m (angle φ y) true) z) * exp k) := by
    refine (hw.sum.hasSum.mul_right (exp k)).congr_fun fun z ↦ ?_
    rw [G.tilt_formula,mul_assoc,←exp_add,show k = _ from rfl,planLevel,
      ←realImage_int,angle_dot]
    unfold k
    rw [sub_add_cancel]
    rfl
  have hh := D.log_ratio G ht ht' hU hl h₀
  unfold transform
  rw [he.tsum_eq]
  refine ⟨he.summable,mul_pos hh.1 (exp_pos k),?_⟩
  rw [log_mul hh.1.ne' (exp_pos k).ne',log_exp]
  unfold k
  rw [add_sub_cancel_right]
  exact hh.2

end Blocks

end
end
end PolynomialVisits
