module

public import PolynomialVisits.Multipliers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted variation and projected maximum on the central box -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → ℝ≥0}
  {j : ℕ} {B δ L K M D W : ℝ} {x v : ι → ℤ}
  {Y : Type*} [AddCommGroup Y] {φ : (ι → ℤ) →+ Y}
  {p : (ι → ℤ) → ℝ} {l f a b : (ι → ℤ) → ℂ}

def sliceLaw (T : Set (ι → ℤ)) (v : ι → ℤ) (l f : (ι → ℤ) → ℂ) (z : ι → ℤ) :=
  if z + v ∈ T then l z * f z else 0

def centralPart (t : ι → ℝ≥0) (δ : ℝ) (j : ℕ) (g : (ι → ℤ) → ℂ) :=
  (centralBox t δ j : Set (ι → ℤ)).indicator g

def outerPart (t : ι → ℝ≥0) (δ : ℝ) (j : ℕ) (g : (ι → ℤ) → ℂ) :=
  (centralBox t δ j : Set (ι → ℤ))ᶜ.indicator g

omit [Fintype ι] [DecidableEq ι] in
theorem slice_difference (T : Set (ι → ℤ)) (v : ι → ℤ) (l f : (ι → ℤ) → ℂ) :
    T.indicator (difference v l f) = fun x ↦
      sliceLaw T v l f (x-v) - sliceLaw T 0 (fun _ ↦ 1) f x := by
  funext x
  by_cases hx : x ∈ T <;> simp [sliceLaw, difference,hx]

theorem Controlled.slice_bound (hc : Controlled t j δ B l) (hv : length₁ v ≤ 1)
    (hj : 8 ≤ δ*j) (hd : 0 < δ) (hb : 0 < B) (f : (ι → ℤ) → ℂ) (x : ι → ℤ) :
    ‖sliceLaw (centralBox t δ j) v l f x‖ ≤ localFactor δ B * ‖f x‖ := by
  unfold sliceLaw
  split
  · next hx =>
    have hx' : x ∈ box t (δ*j) := by
      have hh := (show (length₁ v:ℝ) ≤ (↑(1:ℕ):ℝ) from Nat.cast_le.mpr hv)
      have hs : -(v) + (x+v) ∈ box t (δ*j) := by
        rw [add_comm]
        apply box_add (box_mono (by linarith : δ*j/2/2 ≤ δ*j/2) hx)
        rw [length₁_neg]
        simp only [Nat.cast_one] at hh
        linarith
      simpa [add_comm,add_left_comm,add_assoc] using hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc.localBound x hx') (norm_nonneg _)
  · rw [norm_zero]
    unfold localFactor
    positivity

omit [Fintype ι] [DecidableEq ι] in
theorem peak_domination (hw : 0 ≤ W) (hL : 0 ≤ L)
    (hs : Summable p) (hk : ∀ y, W * pushMass φ p y ≤ K)
    (hf : ∀ x, ‖f x‖ ≤ L * p x) : Peak φ W f (L*K) := by
  have ha := Summable.of_norm_bounded (hs.mul_left L) hf
  refine ⟨ha,fun y ↦ ?_⟩
  have hh : pushMass φ (fun x ↦ ‖f x‖) y ≤ L * pushMass φ p y := by
    unfold pushMass
    rw [← tsum_mul_left]
    exact (ha.norm.subtype (· ∈ φ ⁻¹' {y})).tsum_le_tsum (fun x ↦ hf x)
      ((hs.mul_left L).subtype _)
  refine (mul_le_mul_of_nonneg_left ((pushMass_norm φ ha y).trans hh) hw).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hk y) hL

theorem central_peak (hc : Controlled t j δ B l) (hv : length₁ v ≤ 1)
    (hj : 8 ≤ δ*j) (hd : 0 < δ) (hb : 0 < B) (hw : 0 ≤ W)
    (hs : Summable p) (hk : ∀ y, W * pushMass φ p y ≤ K)
    (hf : ∀ x, ‖f x‖ ≤ p x) :
    Peak φ W (centralPart t δ j (difference v l f)) (2 * localFactor δ B * K) := by
  have hj' : 0 < (j:ℝ) := pos_of_mul_pos_right (by linarith : 0 < δ*j) hd.le
  have hL : 0 ≤ localFactor δ B := by unfold localFactor; positivity
  have h₁ := peak_domination hw hL hs hk
    (fun x ↦ (hc.slice_bound hv hj hd hb f x).trans (mul_le_mul_of_nonneg_left (hf _) hL))
  have h₂ := peak_domination hw hL hs hk (fun x ↦
    ((controlled_one t hd hb hj').slice_bound (v := 0) (by simp [length₁]) hj hd hb f x).trans
      (mul_le_mul_of_nonneg_left (hf _) hL))
  rw [centralPart,slice_difference]
  exact ((h₁.translate v).sub hw h₂).mono (by linarith)

theorem central_variation (hc : Controlled t j δ B l) (hv : length₁ v ≤ 1)
    (hj : 8 ≤ δ*j) (hd : 0 < δ) (hb : 0 < B) (hf : Variation f D) :
    Variation (centralPart t δ j (difference v l f)) (2 * localFactor δ B * D) := by
  have hj' : 0 < (j:ℝ) := pos_of_mul_pos_right (by linarith : 0 < δ*j) hd.le
  have hh {l' v'} (hu : Controlled t j δ B l') (hv' : length₁ v' ≤ 1) :
      Variation (sliceLaw (centralBox t δ j) v' l' f) (localFactor δ B * D) := by
    intro T
    refine (sum_le_sum (s := T) (fun x _ ↦ hu.slice_bound hv' hj hd hb f x)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hf _) (by unfold localFactor; positivity)
  have he := (hh hc hv).comp (u := fun x ↦ x-v) (fun _ _ h ↦ sub_left_inj.mp h)
  rw [centralPart,slice_difference]
  exact (he.sub (hh (controlled_one t hd hb hj') (v' := 0) (by simp [length₁]))).mono (by linarith)

end
end
end PolynomialVisits
