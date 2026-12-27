module

public import PolynomialVisits.SmallPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling the prime normalization with separate linear and quadratic terms -/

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

def smallCost (ι : Type*) [Fintype ι] (C : ℝ) :=
  (highCost ι+(1+Fintype.card ι)) * (C * (1/(1-3/4)) * ((3/2)^2+3/2))

theorem smallCost_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) :
    0 ≤ smallCost ι C := by unfold smallCost highCost; positivity

def smallBaseCost (ι : Type*) [Fintype ι] (C : ℝ) :=
  3*smallCost ι C + Fintype.card ι*C*2

theorem smallBaseCost_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) :
    0 ≤ smallBaseCost ι C :=
  add_nonneg (mul_nonneg (by norm_num) (smallCost_nonneg _ hc)) (by positivity)

include hr hr' hθ H hp₁ hot hd in
theorem RootLimit.small_base :
    |normalization P s p (primeBias L t m θ p)-1 - weightedRate P p (increments θ)| ≤
      smallCost ι C * (r*(1/(p:ℝ)^2)+r^2*blemish d p) := by
  have ha : (2:ℝ) ≤ p := by exact_mod_cast hp₁.two_le
  have hb : (3/2:ℝ) / p ≤ 3/4 :=
    (div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith)
  have he (d : ℕ) := H.danger_mean hp₁ s d (by norm_num : (0:ℝ) ≤ 3/2) le_rfl hb (by norm_num)
  have hh : 0 ≤ highCost ι := by unfold highCost; positivity
  have hs := ((he 1).scale (mul_nonneg hh hr)).add
    ((he d).scale (by positivity : 0 ≤ (1+(Fintype.card ι:ℝ))*r^2))
  have hm := H.exact_law hp₁ s
  have hx := compare_series (Weight.of_sum (exact_nonneg hp₁ P s) hm)
    (H.linearHits_sum hp₁ s (increments θ)) hs (fun u hu ↦ small_error hp₁ hd hr hr' hθ hu m)
  have hn : (∑' u, exactMass P s p u * (exp (toRealVec (score m p u) ⬝ᵥ θ)-1)) =
      normalization P s p (primeBias L t m θ p)-1 := by
    have hu := (hx.1.hasSum.add hm).tsum_eq
    simp only [mul_sub,mul_one,sub_add_cancel] at hu
    unfold normalization
    simp only [change,primeBias,ite_eq_left hot]
    rw [hu,add_sub_cancel_right]
    simp only [mul_sub,mul_one]
  rw [←hn]
  refine hx.2.trans ?_
  have hz : blemish 1 p = 1/(p:ℝ)^2 := by simp [blemish,flag,hp₁.not_dvd_one]
  rw [hz,smallCost,mul_add _ (r*_)]
  have hc := H.pos
  have hp := blemish_nonneg d p
  apply add_le_add
  · rw [add_mul (highCost ι),add_mul]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
    ring
  · conv_rhs => rw [add_mul (highCost ι),add_mul]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by positivity))
    ring

include hr hr' hθ H hp₁ hot hd in
theorem RootLimit.small_linear :
    |normalization P s p (primeBias L t m θ p)-1| ≤ smallBaseCost ι C*r/p := by
  have hx := H.small_base (m := m) hp₁ hot hd hr hr' hθ
  have hi := weightedRate_le H hp₁ s (increments_le hr' hθ)
  have h₀ : (1:ℝ) ≤ p := by exact_mod_cast hp₁.pos
  have h₁ : r^2 ≤ r := by nlinarith
  have hn : 1/(p:ℝ)^2 ≤ 1/(p:ℝ) := div_le_div_of_nonneg_left zero_le_one
    (by linarith) (by nlinarith)
  have hh := add_le_add (mul_le_mul_of_nonneg_left hn hr)
    (mul_le_mul h₁ (blemish_le hp₁ d) (blemish_nonneg d p) hr)
  have hu := (abs_sub_le (normalization P s p (primeBias L t m θ p)-1)
    (weightedRate P p (increments θ)) 0)
  rw [sub_zero,sub_zero] at hu
  refine hu.trans ((add_le_add (hx.trans (mul_le_mul_of_nonneg_left hh
    (smallCost_nonneg _ H.pos))) hi).trans (le_of_eq ?_))
  unfold smallBaseCost
  ring

end Valuations

end
end
end PolynomialVisits
