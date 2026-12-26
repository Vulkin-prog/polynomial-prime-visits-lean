module

public import PolynomialVisits.RepeatedHits
public import PolynomialVisits.MomentTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential estimate for each coordinate of the product model -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}

def hits {ι : Type*} (i : ι) (m : Bool) (a : T → ι → ℕ) :=
  ∑ p : T, (count m (a p i) : ℝ)

def intensity {ι : Type*} (P : ι → ℤ[X]) (T : Finset ℕ) (i : ι) :=
  ∑ p : T, (hitRate P p i:ℝ)

theorem RootLimit.hit_moment (H : RootLimit P C) (hp : ∀ p ∈ T, p.Prime)
    (s : ι → ℤ) (i : ι) (m : Bool) (ht : |θ| ≤ 1/4) :
    Moment (distribution P s T) (fun a ↦ exp (θ * hits i m a))
      (exp ((θ + θ^2) * intensity P T i + 32*C*|θ|)) := by
  let f (p : T) (u : ι → ℕ) := exactMass P s p u * exp (θ*(count m (u i):ℝ))
  have hf (p : T) (u : ι → ℕ) : 0 ≤ f p u :=
    mul_nonneg (exact_nonneg (hp _ p.2) P s u) (exp_pos _).le
  have he (a : T → ι → ℕ) : distribution P s T a * exp (θ * hits i m a) =
      ∏ p : T, f p (a p) := by
    rw [hits,mul_sum,exp_sum,distribution,←prod_mul_distrib]
  refine finite_moment (H.weight hp s) (fun _ ↦ (exp_pos _).le) fun S ↦ ?_
  simp_rw [he]
  refine (finite_mass_le hf S).trans ((prod_le_prod₀
    (fun p _ ↦ sum_nonneg fun u _ ↦ hf p u)
    (fun p _ ↦ H.exact_hit (hp _ p.2) s i _ m ht)).trans ?_)
  rw [←exp_sum,exp_le_exp,sum_add_distrib,←mul_sum,intensity]
  refine add_le_add le_rfl ?_
  have hd : ∑ p : T, 1/(p.val:ℝ)^2 ≤ 2 := by
    have hu := squared_reciprocals (T := T) (by norm_num : (0:ℝ) < 1)
      (fun p hx ↦ by exact_mod_cast (hp p hx).one_le)
    rw [←sum_attach T (fun p ↦ 1/(p:ℝ)^2),div_one] at hu
    exact hu
  have hc := H.pos
  have ht' := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 16*C*|θ|)
  simp only [mul_sum,mul_one_div] at ht'
  exact ht'.trans_eq (by ring)

theorem RootLimit.hit_centered (H : RootLimit P C) (hp : ∀ p ∈ T, p.Prime)
    (s : ι → ℤ) (i : ι) (m : Bool) (ht : |θ| ≤ 1/4) :
    Moment (distribution P s T) (fun a ↦ exp (θ * (hits i m a - intensity P T i)))
      (exp (θ^2 * intensity P T i + 32*C*|θ|)) := by
  have hh := (H.hit_moment hp s i m ht).scale (exp_pos (-(θ*intensity P T i))).le
  simp only [←exp_add] at hh
  simp_rw [show ∀ x : ℝ, -(θ*intensity P T i)+θ*x = θ*(x-intensity P T i) by intro x; ring] at hh
  exact hh.weaken (by apply exp_le_exp.mpr; linarith)

end
end
end PolynomialVisits.Valuations
