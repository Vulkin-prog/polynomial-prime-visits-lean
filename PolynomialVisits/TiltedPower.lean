module

public import PolynomialVisits.TiltedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The extra Rankin power under a normalized tilt -/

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

def tiltCost (C R ρ : ℝ) :=
  baseCost C R * shellCost C R ρ * (1 / (1 - ρ))

theorem tiltCost_nonneg (hc : 0 ≤ C) (hb : ρ < 1) (R : ℝ) :
    0 ≤ tiltCost C R ρ :=
  mul_nonneg (mul_nonneg (baseCost_pos C R).le (shellCost_nonneg hc hb R))
    (one_div_nonneg.mpr (sub_nonneg.mpr hb.le))

theorem Bias.power (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (V : Finset (ι → ℕ)) (hw : 1 ≤ w) (ha : q * w / p ≤ ρ) (hb : ρ < 1) :
    (∑ u ∈ V, reweight P s p f u * w^(high u)) ≤
      exp (tiltCost C R ρ * (w - 1) / p) := by
  have hq : 0 ≤ q := zero_le_one.trans F.base
  have ha₀ : q / p ≤ ρ :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hq hw)
      (Nat.cast_nonneg p)).trans ha
  let n := V.sup high
  let a := reweight P s p f
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h₁ : 0 ≤ w := zero_le_one.trans hw
  have h₂ : (∑ u ∈ V, a u * w^(high u)) =
      (∑ u ∈ V, a u) + (w-1) * ∑ i ∈ range n, w^i *
        ∑ u ∈ V, a u * flag (i+1 ≤ high u) := by
    conv_rhs =>
      arg 2
      arg 2
      enter [2,i]
      rw [mul_sum]
    rw [sum_comm,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun u h ↦ ?_
    have hb : high u ≤ n := le_sup h
    rw [power_indicator w _ hb]
    simp_rw [mul_left_comm (w^_) (a u), ←mul_sum]
    ring
  have h₃ : (∑ i ∈ range n, w^i * ∑ u ∈ V, a u * flag (i+1 ≤ high u)) ≤
      tiltCost C R ρ / p := by
    have hc := mul_nonneg (baseCost_pos C R).le (shellCost_nonneg H.pos hb R)
    unfold tiltCost
    rw [mul_div_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (partial_geometric
      (by positivity) ha hb n) (div_nonneg hc h₀.le))
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ le_trans
      (mul_le_mul_of_nonneg_left (F.weighted_tail H hp s V ha₀ hb i)
        (pow_nonneg h₁ i)) ?_
    rw [mul_div_right_comm q, mul_pow]
    exact le_of_eq (by ring)
  have he : (∑ u ∈ V, a u) ≤ 1 := by
    have hi := F.reweight_law H hp s ha₀ hb
    exact (hi.summable.sum_le_tsum V
      (fun u _ ↦ F.reweight_nonneg H hp s ha₀ hb u)).trans_eq hi.tsum_eq
  rw [show reweight P s p f = a from rfl,h₂]
  refine le_trans (add_le_add he
    (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hw))) ?_
  exact le_trans (le_of_eq (by ring)) (add_one_le_exp _)

def tiltSlack (A C R ρ : ℝ) :=
  exp (4*A) * (1 + shellCost C R ρ) * exp R

theorem tiltSlack_pos (hc : 0 ≤ C) (hb : ρ < 1) (A R : ℝ) :
    0 < tiltSlack A C R ρ := by
  have := shellCost_nonneg hc hb R
  unfold tiltSlack
  positivity

theorem Bias.retain (F : Bias R q f) (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (ha : q / p ≤ ρ) (hb : ρ < 1) (hu : high u ≤ 1) :
    exactMass P s p u ≤ ((1 + shellCost C R ρ) * exp R) * reweight P s p f u := by
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hz : normalization P s p f ≤ 1 + shellCost C R ρ :=
    (F.norm_upper H hp s ha hb).trans
      (add_le_add_right (div_le_self (shellCost_nonneg H.pos hb R) h₁) _)
  have he : 1 ≤ exp R * f u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (F.lower u) (exp_pos R).le)
    rw [←exp_add,one_le_exp_iff]
    linarith [mul_le_of_le_one_right F.size
      (show (high u:ℝ) ≤ 1 by exact_mod_cast hu)]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz
    (mul_nonneg (exp_pos R).le (F.reweight_nonneg H hp s ha hb u)))
  rw [mul_left_comm,reweight,mul_div_cancel₀ _ (F.norm_pos H hp s ha hb).ne',
    change,mul_left_comm]
  exact le_mul_of_one_le_right (exact_nonneg hp P s u) he

def biasedPower (P : ι → ℤ[X]) (s : ι → ℤ) (g : ℕ → (ι → ℕ) → ℝ)
    (w₀ : T → ℝ) (p : T) (u : ι → ℕ) :=
  reweight P s p.val (g p.val) u * (w₀ p)^high u

variable {g : ℕ → (ι → ℕ) → ℝ} {Q : ℕ → ℝ} {A : ℝ} {w₀ : T → ℝ}

theorem RootLimit.biased_comparison (H : RootLimit P C) (s : ι → ℤ)
    (hp : ∀ p ∈ T, p.Prime) (hF : ∀ p ∈ T, Bias R (Q p) (g p))
    (hw : ∀ p, 1 ≤ w₀ p) (ha : ∀ p : T, Q p.val * w₀ p / p.val ≤ ρ)
    (hb : ρ < 1) (hA : tiltCost C R ρ ≤ 4*A) :
    Comparison P s T (biasedPower P s g w₀) (powerCost A w₀) (tiltSlack A C R ρ) := by
  have hq (p : T) : Q p.val / p.val ≤ ρ := by
    have hu : 0 ≤ Q p.val := zero_le_one.trans (hF _ p.2).base
    exact (div_le_div_of_nonneg_right (le_mul_of_one_le_right hu (hw p))
      (Nat.cast_nonneg _)).trans (ha p)
  have hz (p : T) (u : ι → ℕ) := (hF _ p.2).reweight_nonneg H
    (hp _ p.2) s (hq p) hb u
  refine ⟨hp,tiltSlack_pos H.pos hb A R,fun p ↦ (exp_pos _).le,fun p i ↦ ?_,
    fun p u ↦ mul_nonneg (hz p u) (pow_nonneg (zero_le_one.trans (hw p)) _),fun p V ↦ ?_⟩
  · have hc := (tiltCost_nonneg H.pos hb R).trans hA
    have hD : powerCost A w₀ p ≤ exp (4*A) := by
      rw [powerCost,exp_le_exp,mul_div_assoc]
      have h' : w₀ p - 1 ≤ Q p.val * w₀ p :=
        (sub_le_self _ zero_le_one).trans (le_mul_of_one_le_left
          (zero_le_one.trans (hw p)) (hF _ p.2).base)
      exact mul_le_of_le_one_right hc ((div_le_div_of_nonneg_right h'
        (Nat.cast_nonneg _)).trans ((ha p).trans hb.le))
    have hj (u : ι → ℕ) (hu : high u ≤ 1) (hl : commonPart P s p i ≤ exactMass P s p u) :
        commonPart P s p i * powerCost A w₀ p ≤
          tiltSlack A C R ρ * biasedPower P s g w₀ p u := by
      have hh := hl.trans ((hF _ p.2).retain H (hp _ p.2) s (hq p) hb hu)
      have hs := shellCost_nonneg H.pos hb R
      have hn : 0 ≤ (1 + shellCost C R ρ) * exp R := by positivity
      rw [mul_comm,tiltSlack,mul_assoc (exp (4*A)),mul_assoc]
      exact mul_le_mul hD (hh.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (hz p u) (one_le_pow₀ (hw p))) hn))
          (commonPart_nonneg (hp _ p.2) ..) (exp_pos _).le
    exact ⟨hj 0 (by rw [high_zero.mpr rfl]; decide) (min_le_left ..),
      hj (firstHit i) (high_firstHit i).le (min_le_right ..)⟩
  · refine le_trans ((hF _ p.2).power H (hp _ p.2) s V (hw p) (ha p) hb) ?_
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr (hw p))) (Nat.cast_nonneg _))

end Valuations

end
end
end PolynomialVisits
