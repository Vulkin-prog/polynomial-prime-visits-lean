module

public import PolynomialVisits.BiasedAtoms
public import PolynomialVisits.WeightedFibres
public import PolynomialVisits.LocalDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tilted coupling and a selected mismatch bound on the lower band -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {E : Finset ℕ} {v : ℕ → ι → ℕ}
  (G : Matched P s E W) (H : RootLimit P C) (hI : Inside L t m θ R δ)

def Matched.bias (G : Matched P s E W) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ)
    (z : ℕ × (W → ι → ℕ)) :=
  G.plan.law z * exp (potential L t m θ z.2 - cumulant P s L t m θ W)

theorem Matched.model_marginal (G : Matched P s E W) (a : W → ι → ℕ) :
    total G.plan.law Prod.snd a = distribution P s W a := by
  rw [total_as_prob,G.second (fun b ↦ b = a)]
  exact total_id _ _

include G H hI in
theorem Matched.rebalance (a : W → ι → ℕ) :
    total G.plan.law Prod.snd a * exp (potential L t m θ a - cumulant P s L t m θ W) =
      biasedLaw P s L t m θ W a := by
  rw [G.model_marginal,(hI.admitted G.prime).density H]

include G H hI in
theorem Matched.bias_weight : Weight (G.bias L t m θ) :=
  G.weight.lift_density ((hI.admitted G.prime).weight H s)
    (g := fun a ↦ exp (potential L t m θ a - cumulant P s L t m θ W))
    (fun _ ↦ (exp_pos _).le) (G.rebalance H hI)

include G H hI in
theorem Matched.bias_model : total (G.bias L t m θ) Prod.snd = biasedLaw P s L t m θ W := by
  funext a
  exact (tilt_total G.plan.law Prod.snd
    (fun a ↦ exp (potential L t m θ a - cumulant P s L t m θ W)) a).trans
    (G.rebalance H hI a)

include G H hI in
theorem Matched.bias_mass : HasSum (G.bias L t m θ) 1 := by
  have he := (G.bias_weight H hI).partition Prod.snd
  rw [G.bias_model H hI] at he
  rw [←he.unique ((hI.admitted G.prime).mass H s)]
  exact (G.bias_weight H hI).sum.hasSum

include G H hI in
theorem Matched.bias_second (Q : (W → ι → ℕ) → Prop) :
    prob (G.bias L t m θ) (fun z ↦ Q z.2) = prob (biasedLaw P s L t m θ W) Q := by
  rw [(G.bias_weight H hI).map_event Prod.snd Q,G.bias_model H hI]

theorem potential_split (hT : T ⊆ W) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ)
    (a : W → ι → ℕ) :
    potential L t m θ a = potential L t m θ (project hT a)
      + potential L t m θ (project (show W \ T ⊆ W from sdiff_subset) a) := by
  simp only [potential_sum]
  exact split_sum hT (fun p ↦ if cutAt (exp L) t < (p.val:ℝ) then
    toRealVec (score m p (a p)) ⬝ᵥ θ else 0)

theorem potential_le (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ)
    (a : W → ι → ℕ) : |potential L t m θ a| ≤ tiltRadius θ * height a := by
  rw [potential_sum,height,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ ↦ ?_)
  split
  · exact score_bound m θ p (a p)
  · rw [abs_zero]
    exact mul_nonneg (radius_pos θ) (Nat.cast_nonneg _)

theorem Matched.bias_support {G : Matched P s E W} {z : ℕ × (W → ι → ℕ)} :
    G.bias L t m θ z ≠ 0 ↔ G.plan.law z ≠ 0 := by
  simp [Matched.bias]

variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}

include H hI in
omit [DecidableEq ι] in
theorem cumulant_lower (hp : ∀ p ∈ W, p.Prime) (s : ι → ℤ) :
    -(baseCost C R * C * (∑ p ∈ W, (p:ℝ)⁻¹)) ≤ cumulant P s L t m θ W := by
  have hh := hI.admitted hp
  rw [←sum_attach W (fun p ↦ (p:ℝ)⁻¹),mul_sum,←sum_neg_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  rw [←div_eq_mul_inv]
  exact ((primeBias_bounds m hI.size L t p).log_estimate H (hp _ p.2) s
    (hh.bound _ p.2) hh.room).1

include H hI in
omit [DecidableEq ι] in
theorem cumulant_upper (hp : ∀ p ∈ W, p.Prime) (s : ι → ℤ) :
    cumulant P s L t m θ W ≤ shellCost C R (ratioCap δ) * (∑ p ∈ W, (p:ℝ)⁻¹) := by
  have hh := hI.admitted hp
  rw [←sum_attach W (fun p ↦ (p:ℝ)⁻¹),mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  rw [←div_eq_mul_inv]
  exact ((primeBias_bounds m hI.size L t p).log_estimate H (hp _ p.2) s
    (hh.bound _ p.2) hh.room).2

def switchCost (C R B : ℝ) := R + 2 * baseCost C R * C * (8*B+12)

theorem switchCost_nonneg (hc : 0 ≤ C) (hr : 0 ≤ R) (hb : 1 ≤ B) :
    0 ≤ switchCost C R B := by
  have := baseCost_pos C R
  have : 0 ≤ B := zero_le_one.trans hb
  unfold switchCost
  positivity

variable {J : ℝ}

include H hI in
omit [DecidableEq ι] in
theorem upper_density (h : Regime J c L u₀) (hb : 1 ≤ B) (s : ι → ℤ)
    (a : above L M B u₀ → ι → ℕ) (hu : height a ≤ u₀) :
    potential L t m θ a - cumulant P s L t m θ (above L M B u₀) ≤
      switchCost C R B * u₀ := by
  have hn := mul_nonneg (baseCost_pos C R).le H.pos
  have hB : 0 ≤ 8*B+12 := by linarith
  have ht := log_le_sub_one_of_pos (show 0 < 2+u₀ from by linarith [h.size])
  have he : ∑ p ∈ above L M B u₀, (p:ℝ)⁻¹ ≤ (8*B+12) * (2*u₀) :=
    (reciprocal_upper h hb (fun _ hp ↦ mem_above hp)).trans
      (mul_le_mul_of_nonneg_left (by linarith [h.size]) hB)
  have hc := cumulant_lower H hI (W := above L M B u₀)
    (fun _ hp ↦ (mem_above hp).1) s
  have hh := (abs_le.mp (potential_le L t m θ a)).2.trans
    (mul_le_mul hI.size hu (height_nonneg a) ((radius_pos θ).trans hI.size))
  unfold switchCost
  linarith only [hh,hc,mul_le_mul_of_nonneg_left he hn]

include hI in
omit [DecidableEq ι] in
theorem Prescription.selected_bias
    (H₀ : Prescription P s S v N C σ L K u₀)
    (G₀ : Matched P s (conditioned P s N S v) W)
    (h : T ⊆ W) (ht : initial T W)
    (hb : ∀ p ∈ T, log p ≤ L/u₀) (hs : Disjoint T S) (Q : (T → ι → ℕ) → Prop)
    (D : ℝ) :
    prob (G₀.bias L t m θ) (fun z ↦
        (disagree P s h z ∧ Q (project h z.2)) ∧
        potential L t m θ (project (show W \ T ⊆ W from sdiff_subset) z.2) -
          cumulant P s L t m θ (W \ T) ≤ D) ≤
      exp D * (44 * loss (σ/2000) u₀ * prob (biasedLaw P s L t m θ T) Q +
        prob (biasedLaw P s L t m θ T) (fun a ↦ Q a ∧ exp (σ*L/100) < bill a)) := by
  let H := H₀.scale.roots
  have hp : ∀ p ∈ T, p.Prime := fun p hp ↦ G₀.prime p (h hp)
  have he := event_partition (G₀.bias_weight H hI) (fun z ↦
        (disagree P s h z ∧ Q (project h z.2)) ∧
        potential L t m θ (project (show W \ T ⊆ W from sdiff_subset) z.2) -
          cumulant P s L t m θ (W \ T) ≤ D) (fun z ↦ project h z.2)
  have hw := (hI.admitted hp).weight H s
  refine hasSum_le (fun a ↦ ?_) he ((((hw.event Q).mul_left _).add
    (hw.event (fun a ↦ Q a ∧ exp (σ*L/100) < bill a))).mul_left _)
  let b := exp (potential L t m θ a - cumulant P s L t m θ T)
  have hb' : 0 < b := exp_pos _
  have hh : biasedLaw P s L t m θ T a = distribution P s T a * b :=
    (hI.admitted hp).density H s a
  by_cases ha' : Q a
  · have hd := (G₀.defect H h ht a).trans_le (H₀.defect_upper hp hb hs a)
    refine ((G₀.bias_weight H hI).on_fibre G₀.weight _ _
      (K := disagree P s h) (D := exp D * b) (by positivity) ?_).trans
      ((mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ exp D * b)).trans ?_)
    · intro z hz hza
      refine ⟨hz.1.1,?_⟩
      change project h z.2 = a at hza
      rw [Matched.bias,mul_comm (G₀.plan.law z)]
      refine mul_le_mul_of_nonneg_right ?_ (G₀.weight.pos _)
      unfold b
      rw [←exp_add,exp_le_exp,potential_split h,cumulant_split h,hza]
      linarith only [hz.2]
    · by_cases hm : exp (σ*L/100) < (bill a:ℝ) <;>
        simp [Matching.part,ha',hm,hh,flag] <;> exact le_of_eq (by ring)
  · have hz := prob_zero (f := G₀.bias L t m θ)
      (H := fun z ↦ ((disagree P s h z ∧ Q (project h z.2)) ∧
        potential L t m θ (project (show W \ T ⊆ W from sdiff_subset) z.2) -
          cumulant P s L t m θ (W \ T) ≤ D) ∧ project h z.2 = a)
      (fun z hz' ↦ (ha' (hz'.2 ▸ hz'.1.1.2)).elim)
    rw [hz]
    simp [Matching.part,ha']

end Valuations

end
end
end PolynomialVisits
