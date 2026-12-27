module

public import PolynomialVisits.DampedProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates on a set of active primes, allowing collisions -/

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

variable {τ y : ℝ}

structure Pool (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ)
    (T : Finset ℕ) (C R δ τ D w : ℝ) : Prop where
  roots : RootLimit P C
  room : Inside L t m θ R δ
  prime : ∀ p ∈ T, p.Prime
  active : ∀ p ∈ T, cutAt (exp L) t < (p:ℝ)
  duration : 1 ≤ τ
  multiplier : 1 ≤ w
  size : 0 ≤ D
  exceptional : ∃ d : ℕ, Carrier P s d ∧ ∑ p ∈ T, blemish d p ≤ D*w
  price : ∑ p ∈ T, (p:ℝ)⁻¹ ≤ D*τ
  intensity : ∀ i, |Valuations.intensity P T i - multiplicity P i * τ| ≤ D
  ample : ∀ i, τ/2 ≤ ∑ p ∈ T, spike P s p i

theorem blemish_sum (hp : ∀ p ∈ T, p.Prime) (d : ℕ) :
    ∑ p ∈ T, blemish d p ≤ 2 + ∑ p ∈ T with p ∣ d, (p:ℝ)⁻¹ := by
  have hr := squared_reciprocals (T := T) (by norm_num : (0:ℝ) < 1)
    (fun p hx ↦ by exact_mod_cast (hp p hx).one_le)
  rw [div_one] at hr
  rw [sum_filter]
  simp only [blemish,sum_add_distrib]
  exact add_le_add hr (sum_le_sum fun p _ ↦ by by_cases h : p ∣ d <;> simp [h,flag])

include H hd in
theorem RootLimit.summed_spike (hp : ∀ p ∈ T, p.Prime) (i : ι) :
    intensity P T i ≤ ∑ p ∈ T, spike P s p i + primeLoss ι C * ∑ p ∈ T, blemish d p := by
  rw [intensity_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun p h ↦ H.spike_lower (hp p h) hd i

variable (G : Pool P s L t m θ T C R δ τ D w)

def poolPower (P : ι → ℤ[X]) (T : Finset ℕ) (θ ξ : ι → ℝ) (n : ℕ) :=
  ∑ p ∈ T, proxy P p θ ξ n

def slopePower (P : ι → ℤ[X]) (θ ξ : ι → ℝ) (n : ℕ) :=
  ∑ i, multiplicity P i * exp (θ i) * (ξ i)^n

def poolMean (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ)
    (m : ι → Bool) (θ : ι → ℝ) (T : Finset ℕ) (ξ : ι → ℝ) :=
  ∑ p ∈ T, signalMean P s L t m θ p ξ

def poolChar (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ)
    (m : ι → Bool) (θ : ι → ℝ) (T : Finset ℕ) (ξ : ι → ℝ) :=
  ∏ p ∈ T, siteChar P s L t m θ p ξ

include G in
theorem Pool.power (ξ : ι → ℝ) (n : ℕ) :
    |poolPower P T θ ξ n - τ * slopePower P θ ξ n| ≤
      Fintype.card ι * D * exp R * tiltRadius ξ ^ n := by
  have he : poolPower P T θ ξ n - τ * slopePower P θ ξ n =
      ∑ i, (Valuations.intensity P T i - multiplicity P i * τ) * exp (θ i) * (ξ i)^n := by
    unfold poolPower proxy slopePower
    rw [sum_comm,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [intensity_sum,←sum_mul]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ ↦ D * exp R * tiltRadius ξ ^ n) fun i _ ↦ ?_)
    (by rw [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring))
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (exp_pos _)]
  exact mul_le_mul (mul_le_mul (G.intensity i) (exp_le_exp.mpr
      ((le_abs_self _).trans ((coord_radius θ i).trans G.room.size))) (exp_pos _).le G.size)
    (pow_le_pow_left₀ (abs_nonneg _) (coord_radius ξ i) n) (by positivity)
    (mul_nonneg G.size (exp_pos _).le)

def meanBudget (ι : Type*) [Fintype ι] (C R δ D : ℝ) :=
  testBound ι C R δ 1 * D + Fintype.card ι * D * exp R

include G in
theorem Pool.drift (ξ : ι → ℝ) :
    |poolMean P s L t m θ T ξ - τ * slopePower P θ ξ 1| ≤
      meanBudget ι C R δ D * w * tiltRadius ξ := by
  obtain ⟨d,hd,he⟩ := G.exceptional
  have hh : |poolMean P s L t m θ T ξ - poolPower P T θ ξ 1| ≤
      testBound ι C R δ 1 * tiltRadius ξ * (D*w) := by
    rw [poolMean,poolPower,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he
      (mul_nonneg (testBound_nonneg ι G.roots.pos G.room.slack R 1) (radius_pos ξ)))
    rw [mul_sum]
    exact sum_le_sum fun p h ↦
      (G.room.signalMean_estimate G.roots (G.prime p h) (G.active p h) hd ξ).2.1
  have hu := G.power ξ 1
  rw [pow_one] at hu
  refine (abs_sub_le _ (poolPower P T θ ξ 1) _).trans ?_
  have h₀ := G.size
  have hn := radius_pos ξ
  unfold meanBudget
  linarith only [hh,hu,mul_le_mul_of_nonneg_right G.multiplier
    (by positivity : 0 ≤ Fintype.card ι * D * exp R * tiltRadius ξ)]

end Valuations

end
end
end PolynomialVisits
