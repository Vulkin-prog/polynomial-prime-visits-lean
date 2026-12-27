module

public import PolynomialVisits.PrimeTilts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates for two successive exponential changes of law -/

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

theorem partial_geometric (hr : 0 ≤ r) (ha : r ≤ ρ) (hb : ρ < 1) (n : ℕ) :
    ∑ i ∈ range n, r^i ≤ 1 / (1 - ρ) := by
  induction n with
  | zero => simp [sub_nonneg.mpr hb.le]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,←sum_mul,pow_zero]
    have h := mul_le_mul ih ha hr (by exact one_div_nonneg.mpr (sub_nonneg.mpr hb.le))
    linarith [show 1 / (1 - ρ) * ρ + 1 = 1 / (1 - ρ) by
      have := sub_pos.mpr hb
      field_simp
      ring]

theorem single_shell (q : ℝ) (hq : 0 ≤ q) (k b n : ℕ) (hb : b ≤ n) :
    q^b * flag (k ≤ b) ≤ q^k * ∑ i ∈ range (n+1), q^i * flag (k+i ≤ b) := by
  have hn : ∀ i, 0 ≤ q^i * flag (k+i ≤ b) :=
    fun i ↦ mul_nonneg (pow_nonneg hq _) (by unfold flag; split <;> norm_num)
  by_cases h : k ≤ b
  · have hi : b-k ∈ range (n+1) := mem_range.mpr (by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (s := range (n+1)) (f := fun i ↦ q^i * flag (k+i ≤ b)) (fun i _ ↦ hn i) hi)
      (pow_nonneg hq _))
    simp [flag,h,Nat.add_sub_of_le h,←pow_add]
  · simp only [flag,h,↓reduceIte,mul_zero]
    exact mul_nonneg (pow_nonneg hq _) (sum_nonneg fun i _ ↦ hn i)

theorem RootLimit.shell_tail (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (V : Finset (ι → ℕ)) (hq : 0 ≤ q) (ha : q / p ≤ ρ) (hb : ρ < 1)
    (hk : 0 < k) :
    ∑ u ∈ V, exactMass P s p u * (q ^ high u * flag (k ≤ high u)) ≤
      C * (1 / (1 - ρ)) * (q / p)^k := by
  let n := V.sup high
  let a := exactMass P s p
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hx : (∑ u ∈ V, a u * (q ^ high u * flag (k ≤ high u))) ≤
      q^k * ∑ i ∈ range (n+1), q^i * ∑ u ∈ V, a u * flag (k+i ≤ high u) := by
    conv_rhs =>
      arg 2
      enter [2,i]
      rw [mul_sum]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun u hu ↦ le_trans
      (mul_le_mul_of_nonneg_left (single_shell q hq k (high u) n (le_sup hu))
        (exact_nonneg hp P s u)) ?_
    change a u * _ ≤ _
    simp_rw [mul_left_comm (q^_) (a u), ←mul_sum]
    exact le_of_eq (by ring)
  refine hx.trans ?_
  have hi : (∑ i ∈ range (n+1), q^i * ∑ u ∈ V, a u * flag (k+i ≤ high u)) ≤
      C / (p:ℝ)^k * (1 / (1 - ρ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (partial_geometric (by positivity) ha hb (n+1))
      (div_nonneg H.pos (pow_nonneg h₀.le _)))
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ le_trans
      (mul_le_mul_of_nonneg_left (H.upper_finite hp s V (k := k+i) (by omega))
        (pow_nonneg hq i)) ?_
    rw [pow_add,div_pow]
    exact le_of_eq (by field_simp)
  apply le_trans (mul_le_mul_of_nonneg_left hi (pow_nonneg hq _))
  rw [div_pow]
  exact le_of_eq (by ring)

/-- Local change of density, with no restriction on the negative directions.
The number `q` is the exponential of the sum of the positive coefficients
on coordinates counted with multiplicity. -/
structure Bias (R q : ℝ) (f : (ι → ℕ) → ℝ) : Prop where
  size : 0 ≤ R
  base : 1 ≤ q
  radius : q ≤ exp R
  zero : f 0 = 1
  lower : ∀ u, exp (-(R * high u)) ≤ f u
  upper : ∀ u, f u ≤ exp R * q ^ high u

def change (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (f : (ι → ℕ) → ℝ) (u : ι → ℕ) :=
  exactMass P s p u * f u

def seriesCost (C R ρ : ℝ) := exp R * (C * (1 / (1 - ρ)))

def shellCost (C R ρ : ℝ) := seriesCost C R ρ * exp R

def baseCost (C R : ℝ) := 2 * exp (R * ((⌈2*C⌉₊ : ℝ) + 1))

theorem baseCost_pos (C R : ℝ) : 0 < baseCost C R := by unfold baseCost; positivity

theorem seriesCost_nonneg (hc : 0 ≤ C) (hb : ρ < 1) (R : ℝ) :
    0 ≤ seriesCost C R ρ := by
  have := sub_pos.mpr hb
  unfold seriesCost
  positivity

theorem shellCost_nonneg (hc : 0 ≤ C) (hb : ρ < 1) (R : ℝ) :
    0 ≤ shellCost C R ρ := mul_nonneg (seriesCost_nonneg hc hb R) (exp_pos R).le

variable {f : (ι → ℕ) → ℝ}

theorem Bias.pos (F : Bias R q f) (u : ι → ℕ) : 0 < f u := (exp_pos _).trans_le (F.lower u)

theorem Bias.change_nonneg (F : Bias R q f) (hp : p.Prime) (P : ι → ℤ[X]) (s : ι → ℤ)
    (u : ι → ℕ) : 0 ≤ change P s p f u :=
  mul_nonneg (exact_nonneg hp P s u) (F.pos u).le

theorem Bias.tail (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (V : Finset (ι → ℕ)) (ha : q / p ≤ ρ) (hb : ρ < 1) (i : ℕ) :
    ∑ u ∈ V, change P s p f u * flag (i+1 ≤ high u) ≤
      shellCost C R ρ / p * (q / p)^i := by
  have hq : 0 ≤ q := zero_le_one.trans F.base
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left
    (H.shell_tail hp s V hq ha hb (Nat.succ_pos i)) (exp_pos R).le) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    have h₀ : 0 ≤ flag (i+1 ≤ high u) := by unfold flag; split <;> norm_num
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (F.upper u) (exact_nonneg hp P s u))
      h₀).trans (le_of_eq (by ring))
  · have hn := seriesCost_nonneg H.pos hb R
    rw [pow_succ]
    unfold shellCost
    calc
      _ = seriesCost C R ρ * q / p * (q / p)^i := by unfold seriesCost; ring
      _ ≤ _ := by gcongr; exact F.radius

theorem Bias.change_bound (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) (V : Finset (ι → ℕ)) :
    ∑ u ∈ V, change P s p f u ≤ 1 + shellCost C R ρ / p := by
  have hi := F.tail H hp s V ha hb 0
  rw [pow_zero,mul_one] at hi
  refine le_trans ?_ (add_le_add (H.exact_le hp s V) hi)
  rw [←sum_add_distrib]
  refine sum_le_sum fun u _ ↦ ?_
  rcases Nat.eq_zero_or_pos (high u) with hu|hu
  · rw [high_zero.mp hu]
    simp [F.zero,change,flag,(show high (0 : ι → ℕ) = 0 from high_zero.mpr rfl)]
  · simp [flag,show 1 ≤ high u from hu,exact_nonneg hp P s u]

theorem Bias.summable (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) : Summable (change P s p f) :=
  summable_of_sum_le (F.change_nonneg hp P s) (F.change_bound H hp s ha hb)

end Valuations

end
end
end PolynomialVisits
