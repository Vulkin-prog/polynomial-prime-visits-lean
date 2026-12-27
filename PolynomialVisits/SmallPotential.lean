module

public import PolynomialVisits.LocalEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two different prices for repeated powers and for coincidences -/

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

variable {τ B₁ y : ℝ}


variable (hr : 0 ≤ r) (hr' : r ≤ 1/8) (hθ : tiltRadius θ ≤ r)

theorem exp_linear (x : ℝ) : |exp x - 1| ≤ exp |x| * |x| := by
  refine abs_le.mpr ⟨?_,?_⟩
  · have hh := le_mul_of_one_le_left (abs_nonneg x) (one_le_exp_iff.mpr (abs_nonneg x))
    linarith [add_one_le_exp x,neg_le_abs x]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [←exp_add,add_neg_cancel,exp_zero] at hh
  have he := mul_le_mul_of_nonneg_left (le_abs_self x) (exp_pos x).le
  linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_abs_self x)) (abs_nonneg x)]

include hr hr' in
theorem small_power {x : ℝ} (n : ℕ) (hx : |x| ≤ r*n) :
    |exp x - 1| ≤ 8*r * (3/2)^n := by
  have hn : (n:ℝ) ≤ 8*(1+1/8:ℝ)^n := by
    linarith [one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/8) n]
  have he : exp r ≤ 5/4 := by
    have hh := abs_exp_sub_one_le (by rw [abs_of_nonneg hr]; linarith : |r| ≤ 1)
    rw [abs_of_nonneg hr] at hh
    linarith [(abs_le.mp hh).2]
  have hp := exp_le_exp.mpr hx
  rw [mul_comm r (n:ℝ),exp_natCast_mul] at hp
  refine (exp_linear x).trans ((mul_le_mul (hp.trans
    (pow_le_pow_left₀ (exp_pos _).le he n)) (hx.trans (mul_le_mul_of_nonneg_left hn hr))
    (abs_nonneg _) (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/4*(1+1/8)) (by norm_num : (5:ℝ)/4*(1+1/8) ≤ 3/2) n)
    (by positivity : 0 ≤ 8*r))
  rw [mul_pow]
  ring

def increments (θ : ι → ℝ) := fun i ↦ exp (θ i)-1

include hθ hr' in
theorem increments_le (i : ι) : |increments θ i| ≤ 2*r :=
  have hh := (coord_radius θ i).trans hθ
  (abs_exp_sub_one_le (hh.trans (by linarith))).trans (by linarith)

theorem low_score (hu : high u ≤ 1) (m : ι → Bool) (p : ℕ) (θ : ι → ℝ) :
    toRealVec (score m p u) ⬝ᵥ θ = linearHits θ u := by
  refine sum_congr rfl fun i _ ↦ ?_
  have hi := (le_high u i).trans hu
  rcases Nat.eq_zero_or_pos (u i) with h|h
  · simp [toRealVec,score,count,h,flag]
  have ha : u i = 1 := by omega
  simp [toRealVec,score,count,ha,flag]

include hr' hθ in
theorem simple_potential (hu : high u ≤ 1) (m : ι → Bool) (p : ℕ) :
    |exp (toRealVec (score m p u) ⬝ᵥ θ)-1 - linearHits (increments θ) u| ≤
      (1+Fintype.card ι)*r^2 := by
  let x := toRealVec (score m p u) ⬝ᵥ θ
  have hx : |x| ≤ r := (score_bound ..).trans
    ((mul_le_of_le_one_right (radius_pos _) (by exact_mod_cast hu)).trans hθ)
  have he : |exp x-1-x| ≤ r^2 :=
    (abs_exp_sub_one_sub_id_le (hx.trans (by linarith))).trans
      (by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx _)
  have hi (i : ι) : |increments θ i - θ i| ≤ r^2 := by
    have hb := (coord_radius θ i).trans hθ
    exact (abs_exp_sub_one_sub_id_le (hb.trans (by linarith))).trans
      (by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb _)
  have hh := linearHits_bound hi u
  simp only [linearHits,mul_sub,sum_sub_distrib] at hh
  refine (abs_sub_le _ x _).trans (le_trans (b := r^2+Fintype.card ι * r^2) (add_le_add he ?_) (le_of_eq ?_))
  · rw [abs_sub_comm,show x = linearHits θ u from low_score hu m p θ]
    exact hh
  ring

def highCost (ι : Type*) [Fintype ι] := (8:ℝ) + 2 * Fintype.card ι

include hr hr' hθ hp₁ hd in
theorem small_error (he : exactMass P s p u ≠ 0) (m : ι → Bool) :
    |exp (toRealVec (score m p u) ⬝ᵥ θ)-1 - linearHits (increments θ) u| ≤
      highCost ι * r * danger 1 p (3/2) u + (1+Fintype.card ι)*r^2 * danger d p (3/2) u := by
  have ha := danger_nonneg (by norm_num : (0:ℝ) ≤ 3/2) 1 p u
  have hb := danger_nonneg (by norm_num : (0:ℝ) ≤ 3/2) d p u
  have hc : 0 ≤ highCost ι := by unfold highCost; positivity
  by_cases hu : 2 ≤ high u
  · have hh : (3/2:ℝ)^high u ≤ danger 1 p (3/2) u := by
      simp [danger,flag,hp₁.not_dvd_one,hu]
    have hn := linearHits_bound (increments_le hr' hθ) u
    have hg := small_power hr hr' (high u)
      ((score_bound m θ p u).trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)))
    refine (abs_sub ..).trans ((add_le_add hg hn).trans
      (le_add_of_le_of_nonneg ?_ (by positivity)))
    refine le_trans (b := highCost ι * r * (3/2)^high u) ?_ (mul_le_mul_of_nonneg_left hh
      (by positivity))
    unfold highCost
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := high u)
      (by norm_num : (1:ℝ) ≤ 3/2)) (by positivity : 0 ≤ Fintype.card ι*(2*r))]
  have hh : 0 ≤ highCost ι * r * danger 1 p (3/2) u + (1+Fintype.card ι)*r^2 * danger d p (3/2) u :=
    by positivity
  by_cases hz : high u = 0
  · rw [high_zero] at hz
    subst u
    simpa [dotProduct,toRealVec,score,count,linearHits,flag] using hh
  by_cases hn : ∃ i, u = firstHit i
  · obtain ⟨i,rfl⟩ := hn
    simpa [increments] using hh
  have hw := (one_le_pow₀ (n := high u) (by norm_num : (1:ℝ) ≤ 3/2)).trans
    (nontrivial_danger hp₁ hd he hz (not_exists.mp hn) (by norm_num))
  exact (simple_potential hr' hθ (by omega : high u ≤ 1) m p).trans
    ((le_mul_of_one_le_right (by positivity) hw).trans (le_add_of_nonneg_left (by positivity)))

end Valuations

end
end
end PolynomialVisits
