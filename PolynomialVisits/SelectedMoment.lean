module

public import PolynomialVisits.DivisorMean
public import PolynomialVisits.ArithmeticLaw
public import PolynomialVisits.BiasedLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A joint exponential moment bound with a single truncation, for mixed counting conventions -/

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

theorem radius_smul (ha : 0 ≤ a) (θ : ι → ℝ) :
    tiltRadius (a • θ) = a * tiltRadius θ := by
  simp [tiltRadius,mul_sum,abs_mul,abs_of_nonneg ha]

theorem lambda_smul (ha : 0 ≤ a) (m : ι → Bool) (θ : ι → ℝ) :
    lambdaPlus m (a • θ) = a * lambdaPlus m θ := by
  rw [lambdaPlus,lambdaPlus,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hm : m i <;> simp [hm,mul_max_of_nonneg _ _ ha]

theorem scaled_payment (m : ι → Bool) (θ : ι → ℝ) (p : ℕ) (u : ι → ℕ)
    (hr : 0 ≤ r) (ha : r * lambdaPlus m θ ≤ A) (hb : r * tiltRadius θ ≤ R) :
    r * (toRealVec (score m p u) ⬝ᵥ θ) ≤ premium A R (high u) := by
  rcases Nat.eq_zero_or_pos (high u) with hu|hu
  · have he : toRealVec (score m p u) = 0 := by
      rw [high_zero.mp hu]
      funext i
      simp [toRealVec,score,count]
    simp [he,premium,hu]
  rw [premium,ite_eq_right hu.ne']
  refine le_trans (mul_le_mul_of_nonneg_left (score_upper m θ p u) hr) ?_
  linarith only [hb,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (high u): (0:ℝ) ≤ high u)]

theorem active_payment (P : ι → ℤ[X]) (s : ι → ℤ) (m : ι → Bool) (θ : ι → ℝ)
    (hL : 0 < L) (ht : t ≤ M) (hr : 0 < r)
    (ha : r * lambdaPlus m θ ≤ A) (hb : r * tiltRadius θ ≤ R) (n : ℕ) :
    potential L t m θ (listing P s (observed L M B) n) ≤
      chargeList A R (maxima (listing P s (observed L t B) n)) / r := by
  rw [le_div_iff₀ hr,mul_comm]
  change r * (toRealVec (readCounts P s (observed L M B) L t m n) ⬝ᵥ θ) ≤ _
  rw [readCounts_eq hL ht,vector,←sum_attach (observed L t B)]
  simp only [dotProduct,toRealVec,Finset.sum_apply,Int.cast_sum,sum_mul]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun p _ ↦ scaled_payment m θ p (order P s n p) hr.le ha hb

def selectedCost (C A R ρ B : ℝ) := A + R + 3 + eulerCost C A R ρ * (8*B+12)

theorem selectedCost_nonneg (hc : 0 ≤ C) (ha : 0 ≤ A) (hr : 0 ≤ R) (hρ : ρ < 1)
    (hb : 1 ≤ B) : 0 ≤ selectedCost C A R ρ B := by
  have := eulerCost_nonneg hc hρ A R
  have := zero_le_one.trans hb
  unfold selectedCost
  positivity

theorem Prescription.selected_moment
    (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hB : 1 ≤ B) (ht : 1 ≤ t) (ht' : t ≤ M) (hr : 1 ≤ r)
    (hb : 4 * Fintype.card ι * B ≤ σ * r)
    (ha : r * lambdaPlus m θ ≤ A) (hw : r * tiltRadius θ ≤ R)
    (hρ : ρ < 1) (hq : ∀ p ∈ observed L t B, exp A / p ≤ ρ) :
    average (conditioned P s N (frozen L M) v) (fun n ↦
      exp (potential L t m θ (listing P s (observed L M B) n))) ≤
      exp (selectedCost C A R ρ B * t) := by
  have hL := H.regime.length
  have hr' := zero_lt_one.trans_le hr
  have hA := (mul_nonneg hr'.le (lambda_bounds m θ).1).trans ha
  have hR := (mul_nonneg hr'.le (radius_pos θ)).trans hw
  have hs : Disjoint (frozen L M) (observed L t B) :=
    Disjoint.mono_right (observed_mono hL ht')
      (show Disjoint (frozen L M) (observed L M B) from sdiff_disjoint.symm)
  have he := H.selected_mean (fun p hh ↦ (mem_observed.mp hh).1) hv hs hr hb hA hR hρ hq
  refine le_trans ?_ (he.trans ?_)
  · exact div_le_div_of_nonneg_right
      (sum_le_sum fun n _ ↦ exp_le_exp.mpr (active_payment P s m θ hL ht' hr' ha hw n))
      (Nat.cast_nonneg _)
  have hg := eulerCost_nonneg H.scale.roots.pos hρ A R
  have hu := (reciprocal_full hL hB (zero_le_one.trans ht) (M := t)).trans
    (show 8*(B+t)+4 ≤ (8*B+12)*t by nlinarith)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (3:ℝ) ≤ exp 3 by linarith [add_one_le_exp (3:ℝ)]) (exp_pos _).le) (exp_pos _).le) ?_
  rw [←exp_add,←exp_add,exp_le_exp,selectedCost]
  linarith only [mul_le_mul_of_nonneg_left hu hg,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ A+R+3 from by positivity)]

end Valuations

end
end
end PolynomialVisits
