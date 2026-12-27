module

public import PolynomialVisits.DeeperTilts
public import PolynomialVisits.FractionalLoss
public import PolynomialVisits.MomentTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tilted mass of the full exceptional set above the quadratic cutoff -/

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

def rareFee (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I)
    (σ B R δ A q ρ : ℝ) (n : ℕ) :=
  fractionalFee n q (commonRate (rowSpeed J c σ B)) (recenterFee J c σ B R δ A q ρ)
    (totalFee J c σ B) (diffCost J c σ B) (jointRate J σ B)

def rarePart (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) (b : Bool) :=
  part (fun z ↦ (1+totalD P s L M B z) * exp (centeredPhase P s L M B t m θ b z))
    (fun z ↦ t^2 ≤ totalD P s L M B z)

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem rarePart_nonneg (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (t : ℝ) (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ)
    (b : Bool) (z : Plans J L M B) : 0 ≤ rarePart P s L M B t m θ b z := by
  have hn := discrepancy_nonnegative P s z
  unfold rarePart part
  split <;> positivity

include D hQ in
omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem Prepared.rare_nonneg (n : ℕ) : 0 ≤ rareFee J c σ B R δ A q ρ n :=
  fractionalFee_nonneg hQ.power (common_pos _ D.speed) (jointRate_pos J D.sigma D.base) ..

include D hQ ht ht' hx hx' in
omit [∀ i, DecidableEq (J i)] in
theorem Prepared.rare_moment (b : Bool) (n : ℕ) :
    Moment G.coupled (fun z ↦ √t ^ n * rarePart P s L M B t m θ b z)
      (rareFee J c σ B R δ A q ρ n * loss (fractionalRate q (jointRate J σ B)) x₀) := by
  have ht₀ := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  let d := jointRate J σ B
  have hp := common_pos _ D.speed
  have hr := jointRate_pos J D.sigma D.base
  have he := D.dtail G (sq_nonneg t) (pow_le_pow_left₀ (by linarith : 0 ≤ t) ht' 2)
  have hh := fractional_moment G.coupled_weight hQ.power hp (discrepancy_nonnegative P s)
    (D.centered_mean G ht ht' hQ b) (D.total_moment G) _ he (d*t^2*log (2+t^2))
  exact (hh.scale (by positivity : 0 ≤ √t ^ n)).weaken
    (fractional_budget hQ.power hp hr (by linarith : 1 ≤ t) hx hx' n ..)

include D hQ ht ht' hx hx' in
omit [∀ i, DecidableEq (J i)] in
theorem Prepared.rare_weight (b : Bool) (n : ℕ) :
    √t ^ n * prob (massProduct (G.tilt t m θ b)) (fun z ↦ t^2 ≤ totalD P s L M B z) ≤
      rareFee J c σ B R δ A q ρ n * loss (fractionalRate q (jointRate J σ B)) x₀ := by
  have he := D.rare_moment G ht ht' hx hx' hQ b n
  let W := weight_product (D.tilt_weight G hQ.room b)
  rw [prob,←tsum_mul_left]
  refine le_trans (Summable.tsum_le_tsum ?_ (((W.part _).sum).mul_left _) he.1) he.2
  intro z
  have hz := G.coupled_weight.pos z
  have hn := discrepancy_nonnegative P s z
  simp only [rarePart,part,G.tilt_formula,centeredPhase,phase]
  split
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (exp_pos _).le (by linarith)) (by positivity)) hz
  simp

def freePeak {r : ∀ i, PolynomialVisits.Row (J i)} (c : Constants I)
    (l : ∀ i, Fin (r i).d → J i → ℤ) (κ : Type*) [Fintype κ] (σ B R δ A q ρ : ℝ) :=
  jointPeak (r := r) c l σ B R δ + rareFee J c σ B R δ A q ρ (Fintype.card κ)


include D hQ ht ht' hx hx' hs hl in
theorem Prepared.free_fibre (b : Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (massProduct (G.tilt t m θ b))
      (fun z ↦ planLevel P s L M B t m φ b z = k ∧ x₀ ≤ totalD P s L M B z) ≤
      freePeak (r := r) c l κ σ B R δ A q ρ * loss (fractionalRate q (jointRate J σ B)) x₀ := by
  have he := D.tilted_fibre G hs hl hQ.room ht ht' hx hx' b k
  have W := weight_product (D.tilt_weight G hQ.room b)
  refine le_trans (mul_le_mul_of_nonneg_left (W.union_le
    (H := fun z ↦ (∀ i, allowedAt P s L M B t b i (z i)) ∧
      planLevel P s L M B t m φ b z = k ∧ x₀ ≤ totalD P s L M B z)
    (K := fun z ↦ t^2 ≤ totalD P s L M B z) ?_) (by positivity)) ?_
  · intro z hz
    refine (le_total (totalD P s L M B z) (t^2)).imp_left fun hu ↦ ⟨fun i ↦ ?_,hz⟩
    cases b
    · trivial
    exact (errorsAt_le P s L M B i z).trans hu
  rw [freePeak,mul_add,add_mul]
  refine add_le_add (he.trans (mul_le_mul_of_nonneg_left ?_
    (jointPeak_nonneg D.sigma D.base))) (D.rare_weight G ht ht' hx hx' hQ b _)
  have he' := fractionalRate_le hQ.power (jointRate_pos J D.sigma D.base)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' hx) (log_nonneg (by linarith))))

include D hU ht ht' hx hx' hs hl in
theorem Prepared.all_levels (b : Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob G.coupled (fun z ↦
        planLevel P s L M B t m φ b z = k ∧ x₀ ≤ totalD P s L M B z) ≤
      freePeak (r := r) c l κ σ B R δ A q ρ *
        exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y -
          fractionalRate q (jointRate J σ B) * x₀ * log (2+x₀)) := by
  have he := D.free_fibre G ht ht' hx hx' hU hs hl b k
  rw [G.level_weight t m y φ b k (fun z ↦ planLevel P s L M B t m φ b z = k ∧ x₀ ≤ totalD P s L M B z) (fun _ hz ↦ hz.1)] at he
  apply le_of_mul_le_mul_left _
    (exp_pos (toRealVec k ⬝ᵥ y - fullK P s L M B t m (angle φ y)))
  rw [mul_left_comm _ (freePeak ..),←exp_add,show
    toRealVec k ⬝ᵥ y - fullK P s L M B t m (angle φ y) +
      (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y -
        fractionalRate q (jointRate J σ B)*x₀*log (2+x₀)) =
      -(fractionalRate q (jointRate J σ B)*x₀*log (2+x₀)) by ring,mul_left_comm]
  exact he

end Blocks

end
end
end PolynomialVisits
