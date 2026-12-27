module

public import PolynomialVisits.SitePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Product comparison retaining the full damping factor -/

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

variable {E : Finset ℕ} {v : ℕ → ι → ℕ} {z : ℕ}
  {e b : T → ℕ} (hp : ∀ p ∈ T, p.Prime)

variable (H : RootLimit P C) (h : Inside L t m θ R δ) (hp₁ : p.Prime)
  (hot : cutAt (exp L) t < (p:ℝ)) (hd : Carrier P s d)
  {ξ : ι → ℝ} {Y U D : ℝ} {f : (ι → ℕ) → ℝ}

structure Damped (z w : ℂ) (D E : ℝ) : Prop where
  left : ‖z‖ ≤ exp (-D)
  right : ‖w‖ ≤ exp (-D)
  dist : ‖z-w‖ ≤ E * exp (-D)

variable {z₁ z₂ w₁ w₂ : ℂ} {D₁ D₂ E₁ E₂ : ℝ}

theorem Damped.nonneg (h : Damped z₁ w₁ D₁ E₁) : 0 ≤ E₁ :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h.dist) (exp_pos _)

theorem Damped.mono (h : Damped z₁ w₁ D₁ E₁) (hd : D₂ ≤ D₁) (he : E₁ ≤ E₂) :
    Damped z₁ w₁ D₂ E₂ :=
  let hu := exp_le_exp.mpr (neg_le_neg hd)
  ⟨h.left.trans hu,h.right.trans hu,h.dist.trans
    (mul_le_mul he hu (exp_pos _).le (h.nonneg.trans he))⟩

theorem Damped.mul (h₁ : Damped z₁ w₁ D₁ E₁) (h₂ : Damped z₂ w₂ D₂ E₂) :
    Damped (z₁*z₂) (w₁*w₂) (D₁+D₂) (E₁+E₂) := by
  constructor
  · rw [norm_mul,neg_add,exp_add]
    exact mul_le_mul h₁.left h₂.left (norm_nonneg _) (exp_pos _).le
  · rw [norm_mul,neg_add,exp_add]
    exact mul_le_mul h₁.right h₂.right (norm_nonneg _) (exp_pos _).le
  rw [show z₁*z₂ - w₁*w₂ = (z₁-w₁)*z₂ + w₁*(z₂-w₂) by ring,neg_add,exp_add]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h₁.dist h₂.left (norm_nonneg _)
      ((norm_nonneg _).trans h₁.dist))
    (mul_le_mul h₁.right h₂.dist (norm_nonneg _) (exp_pos _).le)).trans
      (le_of_eq (by ring))

theorem Damped.product {β : Type*} (T : Finset β) {z w : β → ℂ} {D E : β → ℝ}
    (h : ∀ i ∈ T, Damped (z i) (w i) (D i) (E i)) :
    Damped (∏ i ∈ T, z i) (∏ i ∈ T, w i) (∑ i ∈ T, D i) (∑ i ∈ T, E i) := by
  induction T using Finset.induction_on with
  | empty => constructor <;> simp
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

def siteDamping (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (ξ : ι → ℝ) (a : ℝ) :=
  a * ∑ i, spike P s p i * (1-cos (ξ i))

def dampingRate (ι : Type*) [Fintype ι] (C R δ : ℝ) :=
  floorRate C R δ / (Fintype.card ι + 1)

theorem dampingRate_pos (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (hδ : 0 < δ) (R : ℝ) :
    0 < dampingRate ι C R δ := div_pos (floorRate_pos hc hδ R) (by positivity)

theorem coordinate_max (g : ι → ℝ) (he : a ≤ D / (Fintype.card ι + 1))
    (h₀ : ∀ i, 0 ≤ g i) (h₁ : ∀ i, D * g i ≤ U) (hu : 0 ≤ U) :
    a * ∑ i, g i ≤ U := by
  have hn : (0:ℝ) < Fintype.card ι + 1 := by positivity
  have hh := (le_div_iff₀ hn).mp he
  have hz := sum_le_sum (s := univ) (fun i _ ↦ h₁ i)
  rw [←mul_sum,sum_const,card_univ,nsmul_eq_mul] at hz
  have hg := sum_nonneg (s := univ) (fun i _ ↦ h₀ i)
  apply le_of_mul_le_mul_right _ hn
  linarith only [hz,mul_le_mul_of_nonneg_right hh hg,hu]

theorem combined_damping (g : ι → ℝ) (he : a ≤ D / (Fintype.card ι + 1))
    (h₀ : ∀ i, 0 ≤ g i) (hD : 0 ≤ D)
    (hu : U ≤ 1) (h₁ : ∀ i, U ≤ exp (-(D * g i))) :
    U ≤ exp (-(a * ∑ i, g i)) := by
  rcases isEmpty_or_nonempty ι with h|h
  · simpa using hu
  obtain ⟨i,_,hi⟩ := exists_max_image univ g univ_nonempty
  exact (h₁ i).trans (exp_le_exp.mpr (neg_le_neg (coordinate_max g he h₀
    (fun j ↦ mul_le_mul_of_nonneg_left (hi j (mem_univ j)) hD)
    (mul_nonneg hD (h₀ i)))))

theorem one_char {α : Type*} {μ : α → ℝ} (hw : Weight μ) (hm : HasSum μ 1) (f : α → ℝ) :
    ‖charValue μ f‖ ≤ 1 := by
  have he := hw.char_hasSum f
  rw [←he.tsum_eq]
  exact (norm_tsum_le_tsum_norm he.summable.norm).trans (le_of_eq
    ((tsum_congr (fun z ↦ by
      rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (hw.pos z)])).trans hm.tsum_eq))

include H hp₁ h hot hd in
theorem Inside.site_damped (ha : a ≤ dampingRate ι C R δ)
    (hξ : tiltRadius ξ ≤ U) :
    Damped (siteChar P s L t m θ p ξ) (siteNormal P s L t m θ p ξ)
      (siteDamping P s p ξ a)
      (exp 1 * (localQuadratic ι C R δ U * tiltRadius ξ ^ 2 * blemish d p +
        localCubic ι C R δ * tiltRadius ξ ^ 3 / p)) := by
  let g (i : ι) := spike P s p i * (1 - cos (ξ i))
  have hg (i : ι) : 0 ≤ g i := mul_nonneg (spike_nonneg hp₁ ..) (sub_nonneg.mpr (cos_le_one _))
  have hc := (floorRate_pos H.pos h.slack R).le
  obtain ⟨hw,hm⟩ := h.site H hp₁ s
  constructor
  · exact combined_damping g ha hg hc (one_char hw hm _) (h.site_decay H hp₁ hot s ξ)
  · refine combined_damping g ha hg hc ?_ (h.normal_decay H hp₁ s ξ)
    rw [siteNormal,Complex.norm_exp,exp_le_one_iff,normal_real]
    exact neg_nonpos.mpr (div_nonneg (proxy_nonneg ..) zero_le_two)
  have hb : siteDamping P s p ξ a ≤ 1 := by
    refine coordinate_max g ha hg ?_ zero_le_one
    intro i
    have hu := (h.site_pairs H hp₁ hot s i).1
    have hx : localLaw P s L t m θ p 0 ≤ 1 :=
      (hw.sum.le_tsum 0 (fun j _ ↦ hw.pos j)).trans hm.tsum_eq.le
    have hz := mul_le_mul_of_nonneg_left
      (show 1-cos (ξ i) ≤ 2 by linarith [neg_one_le_cos (ξ i)])
      (mul_nonneg hc (spike_nonneg hp₁ P s i))
    unfold g
    linarith only [hu,hx,hz]
  have he := h.site_comparison H hp₁ hot hd hξ
  rw [mul_right_comm,←exp_add]
  exact he.trans (le_mul_of_one_le_left ((norm_nonneg _).trans he)
    (one_le_exp_iff.mpr (by linarith)))

end Valuations

end
end
end PolynomialVisits
