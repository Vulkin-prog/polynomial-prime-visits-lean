module

public import PolynomialVisits.AlternatingAtoms
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic means, parity imbalance and weighted Cauchy–Schwarz -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

def partialMean (u : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, u j / (j:ℝ)
def lengthH := partialMean (fun _ ↦ 1)
def imbalance := partialMean (fun j ↦ (-1:ℝ)^j)

theorem lengthH_eq (n : ℕ) : lengthH n = (harmonic n:ℝ) := by
  simp [lengthH,partialMean,harmonic_eq_sum_Icc]

theorem lengthH_one (hn : 1 ≤ n) : 1 ≤ lengthH n := by
  unfold lengthH partialMean
  simpa using single_le_sum (f := fun j : ℕ ↦ (1:ℝ)/j)
    (fun _ _ ↦ by positivity) (mem_Icc.mpr ⟨le_rfl,hn⟩)

theorem lengthH_top : Tendsto lengthH atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  intro n
  rw [lengthH_eq]
  exact log_add_one_le_harmonic n

theorem imbalance_succ (n : ℕ) :
    imbalance (n+1) = imbalance n + (-1:ℝ)^(n+1)/(n+1:ℝ) := by
  simp only [imbalance,partialMean,sum_Icc_succ_top (show 1 ≤ n+1 by omega),Nat.cast_add,Nat.cast_one]

theorem imbalance_range (n : ℕ) : -1 ≤ imbalance n ∧ imbalance n ≤ 0 := by
  let Q := fun n ↦ -1 ≤ imbalance n ∧ imbalance n ≤ 0
  suffices hh : Q n ∧ Q (n+1) from hh.1
  induction n with
  | zero => norm_num [Q,imbalance,partialMean]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    have hu := ih.1
    have hv := ih.2
    unfold Q at *
    have he := imbalance_succ n
    rw [imbalance_succ (n+1),Nat.cast_succ]
    have hh := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1)
      (by linarith : (n:ℝ)+1 ≤ n+1+1)
    have ha : (-1:ℝ)^(n+1) = 1 ∨ (-1:ℝ)^(n+1) = -1 := by
      rw [parity_power (j := n+1) rfl]
      rcases (show (n+1)%2 = 0 ∨ (n+1)%2 = 1 by omega) with h|h <;> simp [h]
    have hp : 0 ≤ 1/((n:ℝ)+1+1) := by positivity
    rw [pow_succ (-1:ℝ) (n+1)]
    rcases ha with h|h <;> rw [h] at he ⊢ <;>
      simp only [one_mul,neg_mul,neg_neg,neg_div] at he ⊢ <;> constructor <;> linarith

theorem imbalance_le (n : ℕ) : |imbalance n| ≤ 1 := by
  rw [abs_le]
  exact ⟨(imbalance_range n).1,(imbalance_range n).2.trans zero_le_one⟩

variable {r u : ℕ → ℝ} {a C m : ℝ}

theorem mean_dist (n : ℕ) (u v : ℕ → ℝ) :
    |partialMean u n - partialMean v n| ≤ partialMean (fun j ↦ |u j-v j|) n := by
  rw [partialMean,partialMean,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun j _ ↦ by
    rw [←sub_div,abs_div,show |(j:ℝ)| = (j:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)])

theorem weighted_cs (r : ℕ → ℝ) (n : ℕ) :
    partialMean (fun j ↦ |r j|) n ≤ √(partialMean (fun j ↦ r j^2) n)*√(lengthH n) := by
  have hh : 0 ≤ partialMean (fun j ↦ r j^2) n := sum_nonneg fun _ _ ↦ by positivity
  rw [←sqrt_mul hh]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  have he : 0 ≤ lengthH n := by unfold lengthH partialMean; exact sum_nonneg fun _ _ ↦ by positivity
  rw [sq_sqrt (by positivity)]
  let f (j : ℕ) := |r j| / √j
  let g (j : ℕ) := 1 / √j
  have h₀ (j) : f j * g j = |r j| / (j:ℝ) := by
    unfold f g
    rw [div_mul_div_comm,mul_one,mul_self_sqrt (Nat.cast_nonneg _)]
  have h₁ (j) : f j ^ 2 = r j^2 / (j:ℝ) := by
    unfold f
    rw [div_pow,sq_abs,sq_sqrt (Nat.cast_nonneg _)]
  have h₂ (j) : g j ^ 2 = 1 / (j:ℝ) := by
    unfold g
    rw [div_pow,one_pow,sq_sqrt (Nat.cast_nonneg _)]
  simpa only [lengthH,partialMean,h₀,h₁,h₂] using sum_mul_sq_le_sq_mul_sq (Icc 1 n) f g

theorem Alternating.cs (h : Alternating r m B C n) :
    partialMean (fun j ↦ |r j - predicted m B j|) n ≤ √C*√(lengthH n) :=
  (weighted_cs (fun j ↦ r j - predicted m B j) n).trans
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg _))

end Signs

end
end
end PolynomialVisits
