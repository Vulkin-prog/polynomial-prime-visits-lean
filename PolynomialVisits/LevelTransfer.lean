module

public import PolynomialVisits.LocalError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring complex weighted local estimates through the joint process -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {κ : Type*} [Fintype κ] {φ : (ι → ℤ) →+ (κ → ℤ)}
  {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ} {m : ℕ → ι → ℝ≥0}
  {b : ι → ℝ} {C D B E P K A : ℝ} {k : κ → ℤ}
variable {S : Finset ℕ} {R B₀ : ℝ} {a : ℕ → κ → ℤ}

def coupledGap (μ : Measure Ω) (Z : ℕ → Ω → ι → ℤ) (N : ι → ℕ → Ω → ℕ)
    (F : Ω → ℂ) (φ : (ι → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :=
  weightedLaw μ F (φ ∘ Z j) k - weightedLaw μ F (φ ∘ liftN N j) k

def localPrice (φ : (ι → ℤ) →+ (κ → ℤ)) (h : ℕ) (δ B C D P K : ℝ) :=
  2 * (weightedBound (Fintype.card ι) h δ B C D P K + driftPrice φ C K ^ 2 * errorSeries)

variable (H : Joint μ r N U Z L M h J δ B C D)
  (A₀ : Atoms μ r Z J φ (atomScale (Fintype.card κ)) P K)

include H in
omit [Fintype κ] in
theorem Joint.projected_gap (hF : UnitTest μ F) (hj : j ∈ J)
    (φ : (ι → ℤ) →+ (κ → ℤ)) (k : κ → ℤ) :
    coupledGap μ Z N F φ j k = pushMass φ (shiftResidual μ r N Z F U j) k +
      pushMass φ (correction (fun i ↦ r i j) (meanShift μ F U)) k := by
  have hx := H.measZ j hj
  have hy := liftN_measurable (H.measN j hj)
  have he := (weightedLaw_variation hF.int hx).summable
  have hg := (weightedLaw_variation hF.int hy).summable
  unfold coupledGap shiftResidual atomR
  rw [pushMass_sub φ (he.sub hg) (correction_summable _ _),sub_add_cancel,pushMass_sub φ he hg,
    pushMass_law φ hx hF.int,pushMass_law φ hy hF.int]

include H A₀ in
theorem Joint.local_transfer (hd : 0 < Fintype.card κ) (q : PoissonBounds φ B₀ E K)
    (hr : ∀ j ∈ J, LinearRange b (fun i ↦ r i j) j B₀ E) (hF : UnitTest μ F)
    (a : ℕ → κ → ℤ) :
    ∑ j ∈ J, atomScale (Fintype.card κ) j * ‖coupledGap μ Z N F φ j (a j)‖^2 ≤
      localPrice φ h δ B C D P K := by
  have hh (j) (hj : j ∈ J) := cost_single
    (pushMass_sum φ (H.peak_shiftResidual A₀ hF hj).1).summable (A₀.pw j hj) (a j)
  have hc := (sum_le_sum hh).trans (H.weighted_projection A₀ hF)
  have hu (j) (hj : j ∈ J) := q.correction (hr j hj) H.nonneg
    (H.moment.coord H.measU hF) (a j)
  exact sum_norm_add _ (fun j _ ↦ atomScale_nonneg _ _) (fun j hj ↦ H.projected_gap hF hj φ (a j))
    hc (scaled_sum hd (fun _ hj ↦ H.time hj) hu)

theorem gap_level_bound (hF : UnitTest μ F) {X Y : Ω → κ → ℤ}
    (hx : Measurable X) (hy : Measurable Y) {W : ℝ} (hw : 0 < W)
    (hp : W * μ.real {ω | X ω = k} ≤ P) (hq : W * μ.real {ω | Y ω = k} ≤ K) :
    W * ‖weightedLaw μ F X k - weightedLaw μ F Y k‖^2 ≤ (P+K)^2 * (1/W) := by
  have hh := (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (hF.cell_bound hx k) (hF.cell_bound hy k))) hw.le)
  rw [mul_add W] at hh
  have hg := hh.trans (add_le_add hp hq)
  rw [mul_one_div,le_div_iff₀ hw]
  exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) hg 2)

include H A₀ in
/-- Equation (transfer) including the omitted indices, for any deterministic
choice of one level at each time. The complement is charged its sum of
inverse scales. -/
theorem Joint.transfer (hd : 0 < Fintype.card κ) (q : PoissonBounds φ B₀ E K)
    (hr : ∀ j ∈ J, LinearRange b (fun i ↦ r i j) j B₀ E) (hF : UnitTest μ F)
    (hJ : J ⊆ S) (hs : ∀ j ∈ S, 0 < j) (hx : ∀ j ∈ S, Measurable (Z j))
    (hy : ∀ j ∈ S, ∀ i, Measurable (N i j))
    (hu : ∀ j ∈ S \ J, ∀ k, atomScale (Fintype.card κ) j * μ.real {ω | φ (Z j ω) = k} ≤ P)
    (hv : ∀ j ∈ S \ J, ∀ k, atomScale (Fintype.card κ) j * μ.real {ω | φ (liftN N j ω) = k} ≤ K)
    (he : ∑ j ∈ S \ J, 1 / atomScale (Fintype.card κ) j ≤ R)
    (a : ℕ → κ → ℤ) :
    ∑ j ∈ S, atomScale (Fintype.card κ) j * ‖coupledGap μ Z N F φ j (a j)‖^2 ≤
      (P+K)^2 * R + localPrice φ h δ B C D P K := by
  rw [← sum_sdiff hJ]
  refine add_le_add ?_ (H.local_transfer A₀ hd q hr hF a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  have h := (Finset.mem_sdiff.mp hj).1
  have hφ : Measurable φ := Measurable.of_discrete
  exact gap_level_bound hF (hφ.comp (hx j h)) (hφ.comp (liftN_measurable (hy j h)))
    (scale_pos_time (hs j h)) (hu j hj (a j)) (hv j hj (a j))

end
end
end PolynomialVisits
