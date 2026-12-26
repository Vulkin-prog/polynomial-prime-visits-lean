module

public import PolynomialVisits.SignedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pushforward of a complex measure and contraction on arbitrary fibers -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {X Y E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {p : X → ℝ} {a b f : X → ℂ} {φ : X → Y} {W K P C D : ℝ}

/-- Image under any map, with the full preimage summed in each cell. -/
def pushMass (φ : X → Y) (f : X → E) (y : Y) : E :=
  ∑' x : φ ⁻¹' {y}, f x

theorem pushMass_sum {g : X → E} (φ : X → Y) (hg : Summable g) :
    HasSum (pushMass φ g) (∑' x, g x) := hg.hasSum.tsum_fiberwise φ

theorem pushMass_add {f g : X → E} (φ : X → Y) (hf : Summable f) (hg : Summable g) (y : Y) :
    pushMass φ (fun x ↦ f x + g x) y = pushMass φ f y + pushMass φ g y :=
  (hf.subtype (· ∈ φ ⁻¹' {y})).tsum_add (hg.subtype _)

theorem pushMass_sub {f g : X → E} (φ : X → Y) (hf : Summable f) (hg : Summable g) (y : Y) :
    pushMass φ (fun x ↦ f x - g x) y = pushMass φ f y - pushMass φ g y :=
  (hf.subtype (· ∈ φ ⁻¹' {y})).tsum_sub (hg.subtype _)

theorem pushMass_scale (φ : X → Y) (r : ℂ) (f : X → ℂ) (y : Y) :
    pushMass φ (fun x ↦ r * f x) y = r * pushMass φ f y := tsum_mul_left

theorem pushMass_nonneg (φ : X → Y) (hp : ∀ x, 0 ≤ p x) (y : Y) :
    0 ≤ pushMass φ p y := tsum_nonneg fun x ↦ hp x

theorem pushMass_norm (φ : X → Y) (hf : Summable f) (y : Y) :
    ‖pushMass φ f y‖ ≤ pushMass φ (fun x ↦ ‖f x‖) y :=
  norm_tsum_le_tsum_norm (hf.norm.subtype (· ∈ φ ⁻¹' {y}))

theorem pushMass_l1 (φ : X → Y) (hf : Summable f) :
    (∑' y, ‖pushMass φ f y‖) ≤ ∑' x, ‖f x‖ := by
  have hn := pushMass_sum φ hf.norm
  exact ((pushMass_sum φ hf).summable.norm.tsum_le_tsum
    (pushMass_norm φ hf) hn.summable).trans_eq hn.tsum_eq

theorem Variation.push {C : ℝ} (h : Variation f C) (φ : X → Y) :
    Variation (pushMass φ f) C := by
  intro T
  exact ((pushMass_sum φ h.summable).summable.norm.sum_le_tsum T
    (fun _ _ ↦ norm_nonneg _)).trans ((pushMass_l1 φ h.summable).trans h.bound)

/-- Cauchy--Schwarz allowing zero reference mass off the support. -/
theorem mass_cs (hp : ∀ x, 0 ≤ p x) (hz : ∀ x, p x = 0 → a x = 0)
    (hs : Summable p) (ha : Summable a)
    (he : Summable (fun x ↦ ‖a x‖^2 / p x)) :
    (∑' x, ‖a x‖)^2 ≤ (∑' x, p x) * ∑' x, ‖a x‖^2 / p x := by
  have h0 (x) := div_nonneg (sq_nonneg ‖a x‖) (hp x)
  have hmul (x) : √(‖a x‖^2 / p x) * √(p x) = ‖a x‖ := by
    rcases (hp x).eq_or_lt with h | h
    · simp [hz x h.symm]
    rw [sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _), div_mul_cancel₀ _ (sqrt_pos.2 h).ne']
  refine (le_sqrt (tsum_nonneg fun x ↦ norm_nonneg (a x))
    (mul_nonneg (tsum_nonneg hp) (tsum_nonneg h0))).mp ?_
  apply ha.norm.tsum_le_of_sum_le
  intro T
  have h := sum_mul_sq_le_sq_mul_sq T (fun x ↦ √(‖a x‖^2 / p x)) (fun x ↦ √(p x))
  simp only [hmul, sq_sqrt (hp _), sq_sqrt (h0 _)] at h
  refine (le_sqrt (sum_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (tsum_nonneg hp) (tsum_nonneg h0))).mpr (h.trans ?_)
  rw [mul_comm]
  exact mul_le_mul (hs.sum_le_tsum T (fun x _ ↦ hp x))
    (he.sum_le_tsum T (fun x _ ↦ h0 x)) (sum_nonneg (fun x _ ↦ h0 x)) (tsum_nonneg hp)

theorem pushMass_cs (φ : X → Y) (hp : ∀ x, 0 ≤ p x) (hz : ∀ x, p x = 0 → a x = 0)
    (hs : Summable p) (ha : Summable a)
    (he : Summable (fun x ↦ ‖a x‖^2 / p x)) (y : Y) :
    ‖pushMass φ a y‖^2 ≤ pushMass φ p y * pushMass φ (fun x ↦ ‖a x‖^2 / p x) y := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (pushMass_norm φ ha y) 2).trans ?_
  exact mass_cs (p := fun x : φ ⁻¹' {y} ↦ p x) (a := fun x ↦ a x)
    (fun x ↦ hp x) (fun x ↦ hz x) (hs.subtype _) (ha.subtype _) (he.subtype _)

end
end
end PolynomialVisits
