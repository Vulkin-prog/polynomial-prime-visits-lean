module

public import PolynomialVisits.RankinBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two unconditioned tails in the relative sieve estimate -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}

def tailMass {T : Finset ℕ} (X : ℝ) (μ : (T → ι → ℕ) → ℝ) :=
  ∑' a, μ a * flag (X < (bill a:ℝ))

theorem has_tail {μ : (T → ι → ℕ) → ℝ} (hμ : HasSum μ 1) (hm : ∀ a, 0 ≤ μ a)
    (X : ℝ) :
    HasSum (fun a ↦ μ a * flag (X < (bill a:ℝ))) (tailMass X μ) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le
    (fun a ↦ mul_nonneg (hm a) (flag_bounds _).1) (fun a ↦ ?_) hμ.summable)
  exact mul_le_of_le_one_right (hm a) (flag_bounds _).2

theorem transfer_tail {μ ν : (T → ι → ℕ) → ℝ}
    (hμ : HasSum μ 1) (hm : ∀ a, 0 ≤ μ a)
    (hν : HasSum ν 1) (hn : ∀ a, 0 ≤ ν a)
    (hδ : 0 ≤ c) (h : ∀ a, (bill a:ℝ) ≤ X → |μ a - ν a| ≤ c * ν a) :
    tailMass X μ ≤ tailMass X ν + c := by
  have hw (a) : μ a * flag (X < (bill a:ℝ)) - μ a ≤
      ν a * flag (X < (bill a:ℝ)) - ν a + c * ν a := by
    by_cases ha : X < (bill a:ℝ)
    · simpa [flag,ha] using mul_nonneg hδ (hn a)
    · simp [flag,ha]
      linarith [(abs_le.mp (h a (le_of_not_gt ha))).1]
  linarith [hasSum_le hw ((has_tail hμ hm X).sub hμ)
    (((has_tail hν hn X).sub hν).add (hν.mul_left c))]

theorem RootLimit.model_tail (H : RootLimit P C) (h : Regime C (σ/2000) L u₀)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (s : ι → ℤ) :
    tailMass (exp (σ*L/100)) (distribution P s T) ≤ loss (σ/2000) u₀ := by
  have hr := (rankin_range h).1
  let X := exp (σ*L/100)
  let t := rankin u₀ L
  let d := distribution P s T
  have hd : ∀ a, 0 ≤ d a := distribution_nonneg hp P s
  refine (has_tail (H.model_law hp s) hd X).summable.tsum_le_of_sum_le fun V ↦ ?_
  apply le_of_mul_le_mul_right _ (exp_pos (t * (σ*L/100)))
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) ((H.total_moment h hp hb s V).trans (rankin_gain h))
  intro a _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hd a)
  by_cases ha : X < (bill a : ℝ)
  · rw [flag,ite_eq_left ha,one_mul,exp_le_exp]
    exact mul_le_mul_of_nonneg_left (le_log_iff_exp_le
      (Nat.cast_pos.mpr (bill_pos hp a)) |>.mpr ha.le) hr.le
  · rw [flag,ite_eq_right ha,zero_mul]
    exact (exp_pos _).le

theorem Scale.regime (h : Scale P C σ L K)
    (hu : sieveThreshold C (σ/2000) ≤ u₀) (hl : u₀ ≤ L / log L) :
    Regime C (σ/2000) L u₀ :=
  regime_of_range h.roots.pos (div_pos h.positive (by norm_num)) h.length h.log_length hu hl

theorem Scale.positive_sample (h : Scale P C σ L K) (hn : exp (σ*L) ≤ (N:ℝ))
    (s : ι → ℤ) : 0 < (sample P s N).card :=
  Nat.cast_pos.mp ((exp_pos _).trans_le (h.sample_size hn s))

/-- The super-exponential upper bounds in Lemma 2.1, with no restriction on
the size of the valuations in the tail. -/
theorem Scale.tails (h : Scale P C σ L K) (hn : exp (σ*L) ≤ (N:ℝ))
    (hu : sieveThreshold C (σ/2000) ≤ u₀)
    (hl : u₀ ≤ L / log L)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (s : ι → ℤ) :
    tailMass (exp (σ*L/100)) (distribution P s T) ≤ loss (σ/2000) u₀ ∧
    tailMass (exp (σ*L/100)) (countsLaw P s N T) ≤ 12 * loss (σ/2000) u₀ := by
  have he := h.roots.model_tail (h.regime hu hl) hp hb s
  refine ⟨he,?_⟩
  have ha : exp (σ*L/100) ≤ exp (σ*L/50) :=
    exp_le_exp.mpr (by linarith [mul_pos h.positive (h.regime hu hl).length])
  have ht := transfer_tail (actual_law (h.positive_sample hn s) T)
    (fun a ↦ counts_nonneg a P s N) (h.roots.model_law hp s) (distribution_nonneg hp P s)
    (show 0 ≤ 11 * loss (σ/2000) u₀ by unfold loss; positivity)
    (fun a hb' ↦ h.relative_cell hn hu hl hp hb a (hb'.trans ha) s)
  linarith

end
end
end PolynomialVisits.Valuations
