module

public import PolynomialVisits.CloseVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decay of the long-lag covariance and the complete row estimate -/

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

def farPrice (φ : (ι → ℤ) →+ (κ → ℤ)) (K B D : ℝ) :=
  2 ^ (Fintype.card κ + 1) * K^2 * (projectionSize φ + |spreadPrice φ B D|)

theorem tail_product {p r s K : ℝ} (hs : 0 < s) (hk : 0 ≤ K) (hr : 0 ≤ r)
    (hp : p ≤ K * exp (-(r/s))) : p * r ≤ K * s := by
  refine (mul_le_mul_of_nonneg_right hp hr).trans ?_
  rw [exp_neg,mul_assoc,inv_mul_eq_div]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (exp_pos _)).mpr ?_) hk
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r/s)) hs.le
  rw [mul_add,mul_div_cancel₀ _ hs.ne'] at he
  linarith

variable (H : Observations μ r N L M S b B D)
  (q : PoissonBounds φ B (2*D) K)
  {x y : κ → ℤ}

include H q

theorem Observations.tail_moment (hj : j ∈ S) (x : κ → ℤ) :
    (atomScale (Fintype.card κ) j * hitProb μ (modelAt φ N j) x) *
      (radiusAt φ b j x + spreadPrice φ B D * √j) ≤
    K * (projectionSize φ + |spreadPrice φ B D|) * √j := by
  have hp := H.positive_time hj
  have hs := projectionSize_pos φ
  have ht := H.peak q hj x
  have hk := q.positive
  rw [H.law hj φ] at ht ⊢
  have hd := tail_product (s := projectionSize φ * √j) (r := radiusAt φ b j x)
    (by positivity) hk.le (norm_nonneg _) (q.tail (H.range hj) x)
  rw [mul_add]
  have hn := mul_nonneg (atomScale_nonneg (Fintype.card κ) j)
    (pushMass_nonneg φ (qMass_nonneg (fun i ↦ r i j)) x)
  exact (add_le_add hd (le_trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_abs_self (spreadPrice φ B D)) (sqrt_nonneg (j:ℝ))) hn)
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ |spreadPrice φ B D| * √j)))).trans_eq
      (by ring)

theorem Observations.far (hj : j ∈ S) (hl : l ∈ S) (hjl : 2*j < l) (a : ℕ → κ → ℤ) :
    hitCov μ (modelAt φ N) a j l ≤ farPrice φ K B D * √j / √l := by
  let d := Fintype.card κ
  let P := atomScale d j * hitProb μ (modelAt φ N j) (a j)
  let R := |hitProb μ (modelAt φ N l - modelAt φ N j) (a l-a j) - hitProb μ (modelAt φ N l) (a l)|
  have hp : 0 ≤ P := mul_nonneg (atomScale_nonneg _ _) (hit_nonneg _ _ _)
  have hr : 0 ≤ R := abs_nonneg _
  have ht : j < l := by omega
  have hh : l ≤ 2*(l-j) := by omega
  have he := mul_le_mul_of_nonneg_left (H.diff_mean q hj hl ht (a j) (a l)) hp
  have hu := mul_le_mul_of_nonneg_left (H.tail_moment q hj (a j)) q.positive.le
  have hb : P * (atomScale d (l-j) * √(↑(l-j):ℝ) * R) ≤
      K * (K * (projectionSize φ + |spreadPrice φ B D|) * √j) := by
    refine he.trans ?_
    rw [mul_left_comm]
    exact hu
  have ha := atomScale_double d hh
  have hz : √(l:ℝ) ≤ 2 * √(↑(l-j):ℝ) := by
    simpa only [atomScale,pow_one] using atomScale_double 1 hh
  have hm := mul_le_mul ha hz (sqrt_nonneg _) (mul_nonneg (by positivity) (atomScale_nonneg _ _))
  have hl' : 0 < l := by omega
  rw [hitCov_formula (H.indep hj hl ht.le φ),le_div_iff₀ (by positivity)]
  change P * atomScale d l * R * √(l:ℝ) ≤ _
  calc
    _ = P * R * (atomScale d l * √(l:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (mul_nonneg hp hr)
    _ = 2^(d+1) * (P * (atomScale d (l-j) * √(↑(l-j):ℝ) * R)) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^(d+1))
    _ = _ := by unfold d farPrice; ring

theorem Observations.rows (a : ℕ → κ → ℤ) :
    RowBounds (Fintype.card κ) S (closePrice (Fintype.card κ) K) (farPrice φ K B D)
      (hitCov μ (modelAt φ N) a) := by
  have hk := q.positive
  have hp := projectionSize_pos φ
  exact ⟨by unfold closePrice; positivity,by unfold farPrice; positivity,
    fun j _ l _ ↦ hitCov_symm _ _ _ j l,fun _ hj _ hl h _ ↦ H.close q hj hl h a,
    fun _ hj _ hl h ↦ H.far q hj hl h a⟩

end
end
end PolynomialVisits
