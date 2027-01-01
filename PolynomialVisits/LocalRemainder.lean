module

public import PolynomialVisits.HitProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A summable local remainder for arbitrary functions on the valuation cells -/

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

def blemish (d p : ℕ) := 1/(p:ℝ)^2 + flag (p ∣ d) / p

theorem blemish_nonneg (d p : ℕ) : 0 ≤ blemish d p := add_nonneg
  (by positivity) (div_nonneg (flag_bounds _).1 (Nat.cast_nonneg _))

theorem blemish_le (hp : p.Prime) (d : ℕ) : blemish d p ≤ 2/(p:ℝ) := by
  have hn : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have h₀ := zero_lt_one.trans_le hn
  rw [blemish,show (2:ℝ) = 1+1 by norm_num,add_div]
  exact add_le_add (div_le_div_of_nonneg_left zero_le_one h₀ (by nlinarith))
    (div_le_div_of_nonneg_right (flag_bounds _).2 h₀.le)

def danger {ι : Type*} [Fintype ι] (d p : ℕ) (q : ℝ) (u : ι → ℕ) :=
  q^high u * flag (2 ≤ high u) + flag (p ∣ d) * (q^high u * flag (1 ≤ high u))

theorem danger_nonneg (hq : 0 ≤ q) (d p : ℕ) (u : ι → ℕ) : 0 ≤ danger d p q u :=
  add_nonneg (mul_nonneg (by positivity) (flag_bounds _).1)
    (mul_nonneg (flag_bounds _).1 (mul_nonneg (by positivity) (flag_bounds _).1))

include H hp₁ in
theorem RootLimit.danger_mean (s : ι → ℤ) (d : ℕ) (hq : 0 ≤ q) (hwhat : q ≤ U)
    (ha : q / p ≤ ρ) (hb : ρ < 1) :
    Moment (exactMass P s p) (danger d p q)
      (C * (1 / (1 - ρ)) * (U^2+U) * blemish d p) := by
  have hu := hq.trans hwhat
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hp₁.pos
  have hc := H.pos
  have hd := sub_pos.mpr hb
  refine finite_moment (Weight.of_sum (exact_nonneg hp₁ P s) (H.exact_law hp₁ s))
    (danger_nonneg hq d p) fun V ↦ ?_
  have h₁ := H.shell_tail hp₁ s V hq ha hb (by decide : 0 < 1)
  have h₂ := H.shell_tail hp₁ s V hq ha hb (by decide : 0 < 2)
  have hf := (flag_bounds (p ∣ d)).1
  simp only [danger,mul_add,mul_left_comm _ (flag (p ∣ d)),sum_add_distrib,←mul_sum]
  refine (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ hf)).trans ?_
  rw [pow_one,div_pow,blemish,mul_add _ (1 / (p:ℝ)^2)]
  have he : 0 ≤ C * (1/(1-ρ)) := by positivity
  refine add_le_add ?_ ?_
  · calc
      _ = C*(1/(1-ρ)) * q^2 * (1/(p:ℝ)^2) := by ring
      _ ≤ C*(1/(1-ρ)) * (U^2+U) * (1/(p:ℝ)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_le_of_nonneg (pow_le_pow_left₀ hq hwhat 2) hu) he) (by positivity)
      _ = _ := by ring
  calc
    _ = C*(1/(1-ρ)) * q * (flag (p ∣ d) / (p:ℝ)) := by ring
    _ ≤ C*(1/(1-ρ)) * (U^2+U) * (flag (p ∣ d) / (p:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_of_le (sq_nonneg _) hwhat) he) (by positivity)
    _ = _ := by ring

theorem compare_series {α : Type*} {μ f g E : α → ℝ} (hμ : Weight μ)
    (hg : HasSum (fun u ↦ μ u * g u) D) (he : Moment μ E Y)
    (h : ∀ u, μ u ≠ 0 → |f u - g u| ≤ E u) :
    Summable (fun u ↦ μ u * f u) ∧ |(∑' u, μ u * f u) - D| ≤ Y := by
  have hh (u : α) : ‖μ u * f u - μ u * g u‖ ≤ μ u * E u := by
    by_cases hz : μ u = 0
    · simp [hz]
    rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (hμ.pos u)]
    exact mul_le_mul_of_nonneg_left (h u hz) (hμ.pos u)
  have hs := Summable.of_norm_bounded he.1 hh
  have hf : Summable (fun u ↦ μ u * f u) := by
    simpa only [Pi.add_apply,sub_add_cancel] using hs.add hg.summable
  refine ⟨hf,?_⟩
  rw [←hg.tsum_eq,←hf.tsum_sub hg.summable,←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hh he.1).trans he.2)

theorem linearHits_bound (hy : ∀ i, |ξ i| ≤ Y) (u : ι → ℕ) :
    |linearHits ξ u| ≤ Fintype.card ι * Y := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ ↦ Y) fun i _ ↦ ?_)
    (by rw [sum_const,card_univ,nsmul_eq_mul])
  rw [abs_mul,abs_of_nonneg (flag_bounds _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (flag_bounds _).2).trans (hy i)

include hp₁ hd in
theorem nontrivial_danger (he : exactMass P s p u ≠ 0)
    (hu : high u ≠ 0) (hn : ∀ i, u ≠ firstHit i) (hq : 0 ≤ q) :
    q ^ high u ≤ danger d p q u := by
  have hx : 1 ≤ high u := Nat.pos_of_ne_zero hu
  by_cases hh : 2 ≤ high u
  · rw [danger,flag,ite_eq_left hh,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (flag_bounds _).1
      (mul_nonneg (by positivity) (flag_bounds _).1))
  have hb : p ∣ d := by
    by_contra hb
    obtain ⟨i,hi⟩ := single_support (hd.2 p hp₁ hb) he (by omega) hp₁
    exact hn i hi
  simp [danger,flag,hb,hx,hh]

def residualCost (ι : Type*) [Fintype ι] (C U ρ : ℝ) :=
  (1 + Fintype.card ι) * (C * (1 / (1 - ρ)) * (U^2+U))

include H hp₁ hd in
theorem RootLimit.local_remainder (h₀ : f 0 = 0)
    (h₁ : ∀ i, f (firstHit i) = ξ i)
    (hy : 0 ≤ Y) (hf : ∀ u, |f u| ≤ Y * q ^ high u)
    (hξ : ∀ i, |ξ i| ≤ Y)
    (hq : 1 ≤ q) (hwhat : q ≤ U) (ha : q / p ≤ ρ) (hb : ρ < 1) :
    Summable (fun u ↦ exactMass P s p u * f u) ∧
    |(∑' u, exactMass P s p u * f u) - weightedRate P p ξ| ≤
      residualCost ι C U ρ * Y * blemish d p := by
  have hq₀ := zero_le_one.trans hq
  have hn : 0 ≤ (1 + Fintype.card ι) * Y := by positivity
  have he := (H.danger_mean hp₁ s d hq₀ hwhat ha hb).scale hn
  rw [show residualCost ι C U ρ * Y * blemish d p =
    (1+Fintype.card ι)*Y * (C * (1 / (1 - ρ)) * (U^2+U) * blemish d p)
    by unfold residualCost; ring]
  refine compare_series (Weight.of_sum (exact_nonneg hp₁ P s) (H.exact_law hp₁ s))
    (H.linearHits_sum hp₁ s ξ) he (fun u hu ↦ ?_)
  have hz := mul_nonneg hn (danger_nonneg hq₀ d p u)
  by_cases h : high u = 0
  · rw [high_zero] at h
    simpa [h,h₀,linearHits,flag] using hz
  by_cases hh : ∃ i, u = firstHit i
  · obtain ⟨i,rfl⟩ := hh
    simpa [h₁] using hz
  have hu' := nontrivial_danger hp₁ hd hu h (not_exists.mp hh) hq₀
  refine le_trans (abs_sub ..) ?_
  have hq' := one_le_pow₀ (n := high u) hq
  exact (add_le_add (hf u) ((linearHits_bound hξ u).trans
    (le_mul_of_one_le_right (by positivity) hq'))).trans (by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu' hn)
      exact le_of_eq (by ring))

end Valuations

end
end
end PolynomialVisits
