module

public import PolynomialVisits.BoundaryTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring local bounds at and around a saddle -/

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
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

variable {τ w₀ d₀ C₀ : ℝ} {costs : I → ℝ} {T : Finset ℕ}
    {l : κ → (Σ i, J i) → ℤ}
variable [Nonempty I]

variable [DecidableEq κ] (hl : Lifts φ l)
variable {K : Set (κ → ℝ)} {k k' : κ → ℤ} {V₀ C E U x₀ : ℝ}

variable {r : ∀ i, PolynomialVisits.Row (J i)}
  {ll : ∀ i, Fin (r i).d → J i → ℤ}
  (hs : WeightedScheme (Pair J L M B) φ r) (hr : ∀ i, Lifts (r i).map (ll i))
  (ht : threshold J c σ B R δ ≤ t) (ht' : t ≤ M)
  (hY : Inside L t (joinBlocks m) (angle φ y) R δ)
  (hk : Saddle P φ t k y)

def speedCap (P : ∀ i, J i → ℤ[X]) (R : ℝ) :=
  (∑ i, |slopes P i|) * exp R * R

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem speedCap_nonneg (P : ∀ i, J i → ℤ[X]) (hR : 0 ≤ R) :
    0 ≤ speedCap P R := by unfold speedCap; positivity

omit [Nonempty I] in
theorem plan_path (m : ∀ i, J i → Bool) (t : ℝ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) :
    PathBound G.coupled (planLevel P s L M B t m φ true) (planLevel P s L M B t m φ false)
      (totalD P s L M B) (columnBudget φ) :=
  ⟨G.coupled_weight,(columnBudget_pos _).le,totalD_integer P s,level_gap P s t m φ⟩

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] [DecidableEq κ] in
theorem relative_estimate {a u v X F J₀ : ℝ} (hu : 0 < u) (hv : 0 < v) (hX : 0 ≤ X)
    (hF : F*v ≤ C) (he : u*J₀ ≤ F * (exp a * X)) :
    J₀ ≤ C * (exp a / (u*v)) * X := by
  apply le_of_mul_le_mul_left _ hu
  refine he.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF
      (by positivity : 0 ≤ exp a / (u*v))) hX) hu.le))
  field_simp

include D hs hr ht ht' hY hk in
omit [DecidableEq κ] in
theorem Prepared.near_level (b : Bool) (w : κ → ℤ) (hb : b = true → w = 0)
    (hx : 0 ≤ x₀) (hx' : x₀ ≤ t^2)
    (hw : -toRealVec w ⬝ᵥ y ≤ E*x₀) :
    √t ^ Fintype.card κ * prob G.coupled (fun z ↦
        planLevel P s L M B t m φ b z = k+w ∧ x₀ ≤ totalD P s L M B z) ≤
      localFee (r := r) c ll κ σ B R δ (speedCap P R) *
        (exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y) *
          (exp (E*x₀) * loss (jointRate J σ B) x₀)) := by
  have ht₀ := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  have he := D.tiltlocal G hs hr ht ht' hx hx' hY b (k+w)
    (speedCap_nonneg P ((radius_pos _).trans hY.size)) fun h ↦ by
      rw [hb h,add_zero]
      exact saddle_height hY hk (by linarith)
  refine he.trans (mul_le_mul_of_nonneg_left ?_
    (add_nonneg (jointPeak_nonneg D.sigma D.base) (latePeak_nonneg D.sigma D.base)))
  have ha : toRealVec (k+w) = toRealVec k + toRealVec w := by ext i; simp [toRealVec]
  rw [loss,←exp_add,←exp_add,exp_le_exp,ha,add_dotProduct]
  rw [neg_dotProduct] at hw
  linarith

include D ht ht' hY hk in
omit [DecidableEq κ] in
theorem Prepared.remote_level :
    √t ^ Fintype.card κ * prob G.coupled (fun z ↦ t^2 ≤ totalD P s L M B z) ≤
      latePeak J c κ σ B R (speedCap P R) *
        (exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y) * 1) := by
  have ht₀ := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans ht)
  have he := D.late G hY ht ht' le_rfl (sq_nonneg t) κ
    (speedCap_nonneg P ((radius_pos _).trans hY.size)) (saddle_height hY hk (by linarith))
  rw [mul_one,mul_comm (latePeak ..),←neg_sub (toRealVec k ⬝ᵥ y),exp_neg]
  simpa only [loss,mul_zero,zero_mul,neg_zero,exp_zero,mul_one] using
    (le_inv_mul_iff₀ (exp_pos _)).mpr he

include D hs hr ht ht' hY hk hl in
theorem Prepared.point (ht₁ : poolClock J c B 0 ≤ t)
    (hy : tiltRadius y ≤ V₀) (hc : 0 ≤ C)
    (h₁ : inversionFee J c B R δ φ l * normalizer P φ y ≤ C)
    (h₂ : localFee (r := r) c ll κ σ B R δ (speedCap P R) * normalizer P φ y ≤ C)
    (h₃ : latePeak J c κ σ B R (speedCap P R) * normalizer P φ y ≤ C) :
    PointBound G.coupled (planLevel P s L M B t m φ true) (planLevel P s L M B t m φ false)
      (totalD P s L M B) (columnBudget φ) (V₀*columnBudget φ) t (jointRate J σ B) C k
      (saddleWeight P s L M B t m φ y k) := by
  have ht₂ := (poolClock_one ..).trans ht₁
  have ht₃ := zero_lt_one.trans_le ht₂
  have hu : 0 < √t^Fintype.card κ := by positivity
  have hv := normalizer_pos hl D.slopes_one y
  have he := D.weight_pos hl ht₃ m y k
  have hw := (radius_pos _).trans hy
  have hs₀ := columnBudget_pos φ
  have hat (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ t^2) (b : Bool) :
      prob G.coupled (fun z ↦ planLevel P s L M B t m φ b z = k ∧ x ≤ totalD P s L M B z) ≤
        C * saddleWeight P s L M B t m φ y k * loss (jointRate J σ B) x := by
    have hh := D.near_level G hs hr ht ht' hY hk b 0 (fun _ ↦ rfl) hx hx'
      (E := 0) (by simp [dotProduct,toRealVec])
    rw [add_zero,zero_mul,exp_zero,one_mul] at hh
    exact relative_estimate hu hv (exp_pos _).le h₂ hh
  refine ⟨he.le,hc,mul_nonneg hw hs₀.le,ht₂,jointRate_pos J D.sigma D.base,
    (D.saddle_atom G hl ht₁ ht' hY hk).trans (mul_le_mul_of_nonneg_right h₁ he.le),
    ?_,fun x hx hx' ↦ hat x hx hx' false,?_,?_⟩
  · have hh := hat 0 le_rfl (sq_nonneg t) true
    rw [show loss (jointRate J σ B) 0 = 1 by simp [loss],mul_one] at hh
    exact (G.coupled_weight.mono (fun z hz ↦ ⟨hz,discrepancy_nonnegative P s z⟩)).trans hh
  · intro x hx hx' w hw'
    have h₀ : -toRealVec w ⬝ᵥ y ≤ V₀*columnBudget φ*x := by
      rw [neg_dotProduct,mul_assoc]
      exact (neg_le_abs _).trans ((box_inner hw' (by positivity) y).trans
        (mul_le_mul_of_nonneg_right hy (by positivity)))
    exact relative_estimate hu hv (mul_nonneg (exp_pos _).le (exp_pos _).le) h₂
      (D.near_level G hs hr ht ht' hY hk false w (by simp) hx hx' h₀)
  · simpa only [saddleWeight,mul_one] using relative_estimate hu hv zero_le_one h₃
      (D.remote_level G ht ht' hY hk)

end Blocks

end
end
end PolynomialVisits
