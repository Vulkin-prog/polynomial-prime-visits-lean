module

public import PolynomialVisits.CentralDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the outer box using only fourth moments and maximum atoms -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → ℝ≥0}
  {j : ℕ} {B δ L K M D W : ℝ} {x v : ι → ℤ}
  {Y : Type*} [AddCommGroup Y] {φ : (ι → ℤ) →+ Y}
  {p : (ι → ℤ) → ℝ} {l f a b : (ι → ℤ) → ℂ}

def outerPrice (K M δ B : ℝ) := (2+K) * (farFactor δ B ^ 2 * M)

theorem Controlled.slice_outer (hc : Controlled t j δ B l) (hv : length₁ v ≤ 1)
    (hj : 8 ≤ δ*j) (hd : 0 < δ) (hb : 0 < B) (hf : ∀ x, ‖f x‖ ≤ p x) (x : ι → ℤ) :
    ‖sliceLaw (centralBox t δ j : Set (ι → ℤ))ᶜ v l f x‖ ≤
      p x * (farFactor δ B * radiusSq t x / (j:ℝ)^2) := by
  have hp := (norm_nonneg _).trans (hf x)
  have hr := radiusSq_nonneg t x
  have he : 0 ≤ farFactor δ B * radiusSq t x / (j:ℝ)^2 := by
    unfold farFactor
    positivity
  unfold sliceLaw
  split
  · next hx =>
    have hh : x ∉ box t (δ*j/2/2/2) := by
      intro hx'
      apply hx
      exact box_add hx' (by linarith [(show (length₁ v:ℝ) ≤ 1 by exact_mod_cast hv)])
    rw [norm_mul,mul_comm (p x)]
    exact mul_le_mul (hc.outer x hh) (hf x) (norm_nonneg _) he
  · rw [norm_zero]
    exact mul_nonneg hp he

theorem Controlled.outer_cost (hc : Controlled t j δ B l) (hv : length₁ v ≤ 1)
    (hj : 8 ≤ δ*j) (hd : 0 < δ) (hb : 0 < B) (hw : 0 ≤ W) (hK : 0 ≤ K)
    (hs : HasSum p 2) (hk : ∀ y, W * pushMass φ p y ≤ K)
    (hm : ∀ T : Finset (ι → ℤ), ∑ x ∈ T, p x * radiusSq t x ^ 2 ≤ M * (j:ℝ)^2)
    (hf : ∀ x, ‖f x‖ ≤ p x) :
    let a := sliceLaw (centralBox t δ j : Set (ι → ℤ))ᶜ v l f
    Summable a ∧ lawCost W (pushMass φ a) ≤ outerPrice K M δ B * (1 / (j:ℝ)^2) := by
  have hj' : 0 < (j:ℝ) := pos_of_mul_pos_right (by linarith : 0 < δ*j) hd.le
  have hh (T : Finset (ι → ℤ)) :
      ∑ x ∈ T, p x * (farFactor δ B * radiusSq t x / (j:ℝ)^2)^2 ≤
        farFactor δ B ^ 2 * M * (1 / (j:ℝ)^2) := by
    have hu := mul_le_mul_of_nonneg_left (hm T) (by positivity :
      0 ≤ farFactor δ B ^ 2 / ((j:ℝ)^2)^2)
    refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
    · rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    field_simp
  have h := projected_domination hw (by norm_num : (0:ℝ) ≤ 2) hK
    (fun x ↦ (norm_nonneg _).trans (hf x)) hs hk hh (hc.slice_outer hv hj hd hb hf)
  exact ⟨h.1,h.2.trans_eq (by unfold outerPrice;ring)⟩

theorem projected_outer (hc : Controlled t j δ B l) (hv : length₁ v ≤ 1)
    (hj : 8 ≤ δ*j) (hd : 0 < δ) (hb : 0 < B) (hw : 0 ≤ W) (hK : 0 ≤ K)
    (hs : HasSum p 2) (hk : ∀ y, W * pushMass φ p y ≤ K)
    (hm : ∀ T : Finset (ι → ℤ), ∑ x ∈ T, p x * radiusSq t x ^ 2 ≤ M * (j:ℝ)^2)
    (hf : ∀ x, ‖f x‖ ≤ p x) :
    Summable (outerPart t δ j (difference v l f)) ∧
    lawCost W (pushMass φ (outerPart t δ j (difference v l f))) ≤
      4 * outerPrice K M δ B * (1 / (j:ℝ)^2) := by
  have hj' : 0 < (j:ℝ) := pos_of_mul_pos_right (by linarith : 0 < δ*j) hd.le
  obtain ⟨h₁,h₁'⟩ := hc.outer_cost hv hj hd hb hw hK hs hk hm hf
  obtain ⟨h₂,h₂'⟩ := (controlled_one t hd hb hj').outer_cost
    (v := 0) (by simp [length₁]) hj hd hb hw hK hs hk hm hf
  have he := h₁.comp_injective (i := fun x ↦ x-v) (fun _ _ h ↦ sub_left_inj.mp h)
  rw [outerPart,slice_difference]
  refine ⟨he.sub h₂, (projected_sub φ hw he h₂).trans ?_⟩
  simp only [Function.comp_def, projected_translate]
  linarith only [h₁',h₂']

end
end
end PolynomialVisits
