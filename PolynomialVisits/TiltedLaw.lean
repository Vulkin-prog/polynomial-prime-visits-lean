module

public import PolynomialVisits.TiltedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local normalizations, including primes dividing every polynomial value -/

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

variable {f : (ι → ℕ) → ℝ}

def normalization (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (f : (ι → ℕ) → ℝ) :=
  ∑' u, change P s p f u

def reweight (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (f : (ι → ℕ) → ℝ) (u : ι → ℕ) :=
  change P s p f u / normalization P s p f

theorem Bias.norm_lower (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) : 1 / baseCost C R ≤ normalization P s p f := by
  let k := ⌈2*C⌉₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hx : 2 * C ≤ (p:ℝ)^k := by
    refine le_trans (Nat.le_ceil _) ?_
    suffices h : ⌈2*C⌉₊ ≤ p ^ k by exact_mod_cast h
    exact (Nat.le_succ _).trans ((Nat.lt_two_pow_self (n := k)).le.trans
      (Nat.pow_le_pow_left hp.two_le k))
  have hy : 1 / 2 ≤ ∑ u ∈ cube ι k, exactMass P s p u := by
    rw [cube_mass hp hk]
    have h := (H.bound s hp hk).trans
      ((div_le_iff₀ (pow_pos h₀ _)).mpr (show C ≤ (1/2:ℝ) * (p:ℝ)^k by linarith))
    linarith
  refine le_trans ?_ ((F.summable H hp s ha hb).sum_le_tsum (cube ι k)
    (fun u _ ↦ F.change_nonneg hp P s u))
  have he : 1 / baseCost C R = (1/2) * exp (-(R * k)) := by
    simp only [baseCost,exp_neg,k,Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right hy (exp_pos _).le) ?_
  rw [sum_mul]
  refine sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left
    (le_trans ?_ (F.lower u)) (exact_nonneg hp P s u)
  rw [exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((mem_cube hk).mp hu).le) F.size

theorem Bias.norm_pos (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) : 0 < normalization P s p f :=
  (one_div_pos.mpr (baseCost_pos C R)).trans_le (F.norm_lower H hp s ha hb)

theorem Bias.norm_upper (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) :
    normalization P s p f ≤ 1 + shellCost C R ρ / p :=
  Real.tsum_le_of_sum_le (F.change_nonneg hp P s) (F.change_bound H hp s ha hb)

theorem Bias.reweight_law (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) :
    HasSum (reweight P s p f) 1 := by
  have h : HasSum (change P s p f) (normalization P s p f) :=
    (F.summable H hp s ha hb).hasSum
  simpa only [div_self (F.norm_pos H hp s ha hb).ne'] using! h.div_const (normalization P s p f)

theorem Bias.reweight_nonneg (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) (u : ι → ℕ) : 0 ≤ reweight P s p f u :=
  div_nonneg (F.change_nonneg hp P s u) (F.norm_pos H hp s ha hb).le

theorem Bias.norm_near_one (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) : 1 - C / p ≤ normalization P s p f := by
  refine le_trans ?_ ((F.summable H hp s ha hb).sum_le_tsum (cube ι 1)
    (fun u _ ↦ F.change_nonneg hp P s u))
  have he : ∑ u ∈ cube ι 1, change P s p f u = 1 - upperMass P s p 1 := by
    refine Eq.trans ?_ (cube_mass hp one_pos P s)
    refine sum_congr rfl fun u hu ↦ ?_
    have hz : u = 0 := high_zero.mp (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ ((mem_cube one_pos).mp hu)))
    rw [hz,change,F.zero,mul_one]
  rw [he]
  exact sub_le_sub_left (by simpa using H.bound s hp one_pos) _

theorem Bias.log_estimate (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) :
    -(baseCost C R * C / p) ≤ log (normalization P s p f) ∧
    log (normalization P s p f) ≤ shellCost C R ρ / p := by
  let Z := normalization P s p f
  have hz : 0 < Z := F.norm_pos H hp s ha hb
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hc := H.pos
  refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos hz),
    le_trans (log_le_sub_one_of_pos hz) (by
      have := F.norm_upper H hp s ha hb
      linarith)⟩
  have he : Z⁻¹ ≤ baseCost C R := by
    rw [inv_le_comm₀ hz (baseCost_pos C R),←one_div]
    exact F.norm_lower H hp s ha hb
  have hh : 1 - Z ≤ C / p := by
    unfold Z
    linarith [F.norm_near_one H hp s ha hb]
  have hi := mul_le_mul_of_nonneg_left hh (inv_pos.mpr hz).le
  rw [mul_sub,mul_one,inv_mul_cancel₀ hz.ne'] at hi
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right he (div_nonneg hc h₀.le)]

theorem Bias.weighted_tail (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (V : Finset (ι → ℕ)) (ha : q / p ≤ ρ) (hb : ρ < 1) (i : ℕ) :
    ∑ u ∈ V, reweight P s p f u * flag (i+1 ≤ high u) ≤
      baseCost C R * shellCost C R ρ / p * (q / p)^i := by
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hn := shellCost_nonneg H.pos hb R
  have hq : 0 ≤ q := zero_le_one.trans F.base
  simp only [reweight,div_mul_eq_mul_div,←sum_div]
  rw [div_eq_inv_mul]
  have hi : (normalization P s p f)⁻¹ ≤ baseCost C R := by
    rw [inv_le_comm₀ (F.norm_pos H hp s ha hb) (baseCost_pos C R),←one_div]
    exact F.norm_lower H hp s ha hb
  refine le_trans (mul_le_mul_of_nonneg_left (F.tail H hp s V ha hb i)
    (inv_pos.mpr (F.norm_pos H hp s ha hb)).le) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hi (by positivity)) ?_
  exact le_of_eq (by ring)

end Valuations

end
end
end PolynomialVisits
