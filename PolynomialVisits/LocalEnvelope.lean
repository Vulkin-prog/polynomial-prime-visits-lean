module

public import PolynomialVisits.LocalRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption of any fixed power into the interior exponential margin -/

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

def gapRate (δ : ℝ) := δ * log 2
def upperBase (R δ : ℝ) := exp R * exp (gapRate δ)
def enlarged (m : ι → Bool) (θ : ι → ℝ) (δ : ℝ) :=
  exp (lambdaPlus m θ) * exp (gapRate δ)
def buffer (R δ : ℝ) (n : ℕ) := exp R * (1 + (n.factorial:ℝ) / gapRate δ ^ n)

theorem gapRate_pos (hδ : 0 < δ) : 0 < gapRate δ := mul_pos hδ (log_pos (by norm_num))

theorem buffer_le (hδ : 0 < δ) (R : ℝ) (n : ℕ) : exp R ≤ buffer R δ n := by
  have := gapRate_pos hδ
  exact le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_right (by positivity))

include h in
theorem Inside.enlarged_bounds :
    1 ≤ enlarged m θ δ ∧ enlarged m θ δ ≤ upperBase R δ := by
  obtain ⟨hl,hu⟩ := lambda_bounds m θ
  exact ⟨one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hl)
    (one_le_exp_iff.mpr (gapRate_pos h.slack).le),
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hu.trans h.size)) (exp_pos _).le⟩

include h hp₁ hot in
theorem Inside.enlarged_ratio : enlarged m θ δ / p ≤ ratioCap δ := by
  simpa only [logRatio,hot,↓reduceIte,enlarged,gapRate] using h.ratio hp₁
    (mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast hp₁.two_le : (2:ℝ) ≤ p)) h.slack.le)

include h in
theorem Inside.power_bound (u : ι → ℕ) (n : ℕ) (p : ℕ) :
    exp (toRealVec (score m p u) ⬝ᵥ θ) * (high u:ℝ)^n ≤
      buffer R δ n * enlarged m θ δ ^ high u := by
  have hg := gapRate_pos h.slack
  have hp := pow_div_factorial_le_exp (gapRate δ * high u) (by positivity) n
  have hu : (high u:ℝ)^n ≤ (1+(n.factorial:ℝ)/gapRate δ^n) * exp (gapRate δ * high u) := by
    rw [div_le_iff₀ (by positivity),mul_pow] at hp
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    refine le_add_of_nonneg_of_le (exp_pos _).le ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine (mul_le_mul (exp_le_exp.mpr ((score_upper m θ p u).trans
    (add_le_add_left h.size _))) hu (by positivity) (exp_pos _).le).trans ?_
  rw [buffer,enlarged,mul_pow,←exp_natCast_mul,←exp_natCast_mul,exp_add,mul_comm (gapRate δ),
    mul_comm (lambdaPlus m θ)]
  exact le_of_eq (by ring)

theorem coord_radius (θ : ι → ℝ) (i : ι) : |θ i| ≤ tiltRadius θ :=
  single_le_sum (f := fun i ↦ |θ i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)

theorem weightedRate_le (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (hξ : ∀ i, |ξ i| ≤ Y) : |weightedRate P p ξ| ≤ Fintype.card ι * C * Y / p := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ ↦ C/p * Y) fun i _ ↦ ?_)
    (by rw [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring))
  rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
  exact mul_le_mul (H.hit_le hp s i) (hξ i) (abs_nonneg _)
    (div_nonneg H.pos (Nat.cast_nonneg _))

def testCost (ι : Type*) [Fintype ι] (C R δ : ℝ) :=
  residualCost ι C (upperBase R δ) (ratioCap δ)

theorem testCost_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (hδ : 0 < δ) (R : ℝ) :
    0 ≤ testCost ι C R δ := by
  have := sub_pos.mpr (ratioCap_lt hδ)
  unfold testCost residualCost upperBase
  positivity

include h hp₁ hot hd H in
theorem Inside.unscaled_test (hn : 0 < n) (hy : 0 ≤ Y)
    (hf : ∀ u, |f u| ≤ Y * (high u:ℝ)^n) :
    Summable (fun u ↦ change P s p (primeBias L t m θ p) u * f u) ∧
    |(∑' u, change P s p (primeBias L t m θ p) u * f u) -
      weightedRate P p (fun i ↦ exp (θ i) * f (firstHit i))| ≤
      testCost ι C R δ * (buffer R δ n * Y) * blemish d p := by
  have hb := buffer_le h.slack R n
  have hb₀ := (exp_pos R).le.trans hb
  have h₀ : f 0 = 0 := by
    have hu := hf 0
    rw [high_zero.mpr rfl,Nat.cast_zero,zero_pow hn.ne',mul_zero] at hu
    exact abs_nonpos_iff.mp hu
  simp only [change,mul_assoc (exactMass _ _ _ _)]
  refine H.local_remainder hp₁ hd (f := fun u ↦ primeBias L t m θ p u * f u)
    (q := enlarged m θ δ)
    (U := upperBase R δ) (ρ := ratioCap δ) (by simp [h₀]) ?_ (mul_nonneg hb₀ hy) ?_ ?_
    h.enlarged_bounds.1 h.enlarged_bounds.2 (h.enlarged_ratio hp₁ hot) (ratioCap_lt h.slack)
  · intro i
    simp [primeBias,hot]
  · intro u
    rw [primeBias,ite_eq_left hot,abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hf u) (exp_pos _).le).trans ?_
    rw [mul_left_comm,mul_comm (buffer ..),mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.power_bound u n p) hy
  intro i
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul ((exp_le_exp.mpr
    ((le_abs_self _).trans ((coord_radius θ i).trans h.size))).trans hb)
    (by simpa only [high_firstHit,Nat.cast_one,one_pow,mul_one] using hf (firstHit i))
      (abs_nonneg _) hb₀

def driftFee (C R δ : ℝ) := C + shellCost C R (ratioCap δ)

include H hp₁ h in
theorem Inside.local_base (s : ι → ℤ) :
    1/baseCost C R ≤ normalization P s p (primeBias L t m θ p) ∧
    |normalization P s p (primeBias L t m θ p) - 1| ≤ driftFee C R δ / p := by
  have hf := primeBias_bounds m h.size L t p
  have ha : exp (logRatio L t m θ p) / p ≤ ratioCap δ := by
    simpa only [exp_zero,mul_one] using h.ratio hp₁
      (mul_nonneg h.slack.le (log_nonneg (by exact_mod_cast hp₁.pos : (1:ℝ) ≤ p)))
  have hb := ratioCap_lt h.slack
  have hs := shellCost_nonneg H.pos hb R
  rw [driftFee,add_div]
  refine ⟨hf.norm_lower H hp₁ s ha hb,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hf.norm_near_one H hp₁ s ha hb,div_nonneg hs (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  linarith only [hf.norm_upper H hp₁ s ha hb,div_nonneg H.pos (Nat.cast_nonneg p : (0:ℝ) ≤ p)]

end Valuations

end
end
end PolynomialVisits
