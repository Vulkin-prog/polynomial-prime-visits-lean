module

public import PolynomialVisits.StepDifference
public import PolynomialVisits.SchurRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covariances of the scaled visit indicators over comparable times -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M j l h : ℕ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] {φ : (ι → ℤ) →+ (κ → ℤ)}
  {b : ι → ℝ} {D B E K : ℝ} {S : Finset ℕ}

def hitCov (μ : Measure Ω) (Y : ℕ → Ω → κ → ℤ) (a : ℕ → κ → ℤ) (j l : ℕ) :=
  atomScale (Fintype.card κ) j * atomScale (Fintype.card κ) l *
    |jointHit μ (Y j) (Y l) (a j) (a l) - hitProb μ (Y j) (a j) * hitProb μ (Y l) (a l)|

def closePrice (d : ℕ) (K : ℝ) := K * (2^d * (K+1) + K)

omit [IsProbabilityMeasure μ] in
theorem hitCov_symm (μ : Measure Ω) (Y : ℕ → Ω → κ → ℤ) (a : ℕ → κ → ℤ) (j l : ℕ) :
    hitCov μ Y a j l = hitCov μ Y a l j := by
  rw [hitCov,hitCov,mul_comm (atomScale _ j),mul_comm (hitProb _ (Y j) _)]
  simp only [jointHit,and_comm]

omit [IsProbabilityMeasure μ] in
theorem hitCov_formula {Y : ℕ → Ω → κ → ℤ} (hi : IndepFun (Y j) (Y l - Y j) μ)
    (a : ℕ → κ → ℤ) :
    hitCov μ Y a j l =
      (atomScale (Fintype.card κ) j * hitProb μ (Y j) (a j)) * atomScale (Fintype.card κ) l *
        |hitProb μ (Y l - Y j) (a l-a j) - hitProb μ (Y l) (a l)| := by
  rw [hitCov,hit_joint hi,← mul_sub,abs_mul,abs_of_nonneg (hit_nonneg _ _ _)]
  ring

variable (H : Observations μ r N L M S b B D)
  (q : PoissonBounds φ B (2*D) K)
  {x y : κ → ℤ}

include H q
theorem Observations.peak (hj : j ∈ S) (x : κ → ℤ) :
    atomScale (Fintype.card κ) j * hitProb μ (modelAt φ N j) x ≤ K := by
  rw [H.law hj φ]
  exact q.peak (H.range hj) x

theorem Observations.step_peak (hj : j ∈ S) (hl : l ∈ S) (hjl : j ≤ l) (z : κ → ℤ) :
    atomScale (Fintype.card κ) (l-j+1) * hitProb μ (modelAt φ N l - modelAt φ N j) z ≤
      2^Fintype.card κ * (K+1) := by
  have hk := q.positive
  obtain rfl|hlt := hjl.eq_or_lt
  · rw [Nat.sub_self,Nat.zero_add,show atomScale (Fintype.card κ) 1 = 1 by simp [atomScale],
      one_mul]
    exact (hit_le_one _ _ _).trans (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (by linarith))
  rw [H.transition hj hl hjl φ]
  have h := atomScale_double (Fintype.card κ) (show l-j+1 ≤ 2*(l-j) by omega)
  refine (mul_le_mul_of_nonneg_right h (pushMass_nonneg _ (qMass_nonneg _) _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((q.peak (H.increment hj hl hlt) z).trans (by linarith))
    (by positivity)

theorem Observations.close (hj : j ∈ S) (hl : l ∈ S) (hjl : j ≤ l) (a : ℕ → κ → ℤ) :
    hitCov μ (modelAt φ N) a j l ≤
      closePrice (Fintype.card κ) K * atomScale (Fintype.card κ) l /
      atomScale (Fintype.card κ) (l-j+1) := by
  let d := Fintype.card κ
  let p := hitProb μ (modelAt φ N l - modelAt φ N j) (a l - a j)
  let u := hitProb μ (modelAt φ N l) (a l)
  have hp : 0 ≤ p := hit_nonneg _ _ _
  have hu : 0 ≤ u := hit_nonneg _ _ _
  have hq := q.positive
  have ha : atomScale d (l-j+1) * p ≤ 2^d * (K+1) :=
    H.step_peak q hj hl hjl _
  have hb : atomScale d (l-j+1) * u ≤ K := by
    have := H.positive_time hj
    exact (mul_le_mul_of_nonneg_right (atomScale_mono d (by omega : l-j+1 ≤ l)) hu).trans
      (H.peak q hl _)
  have he : atomScale d (l-j+1) * |p-u| ≤ 2^d * (K+1) + K := by
    have hu' : |p-u| ≤ p+u := by rw [abs_le]; constructor <;> linarith
    refine (mul_le_mul_of_nonneg_left hu' (atomScale_nonneg _ _)).trans ?_
    rw [mul_add]
    exact add_le_add ha hb
  rw [hitCov_formula (H.indep hj hl hjl φ),le_div_iff₀ (scale_pos_time (Nat.succ_pos _))]
  have hm := mul_le_mul (H.peak q hj (a j)) he (mul_nonneg (atomScale_nonneg _ _) (abs_nonneg _))
    hq.le
  unfold closePrice
  change _ * |p-u| * _ ≤ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm (atomScale_nonneg d l))
  unfold d
  ring

end
end
end PolynomialVisits
