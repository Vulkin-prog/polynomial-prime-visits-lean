module

public import PolynomialVisits.MarginalGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Level transfer for the normalized errors in both parts of the local theorem -/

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
variable [DecidableEq κ] {lift : κ → ι → ℤ} {L₀ : ℕ}

def transferPrice (φ : (ι → ℤ) →+ (κ → ℤ)) (h : ℕ) (δ B C D P K R : ℝ) :=
  (P+K)^2 * R + localPrice φ h δ B C D P K

def transferGap (μ : Measure Ω) (Z : ℕ → Ω → ι → ℤ) (N : ι → ℕ → Ω → ℕ)
    (F : Ω → ℂ) (φ : (ι → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :=
  (atomScale (Fintype.card κ) j:ℂ) * coupledGap μ Z N F φ j k

variable (H : Joint μ r N U Z L M h J δ B C D)
  (O : Observations μ r N L₀ M S b B₀ E)
  (q : PoissonBounds φ B₀ (2*E) K) (hd : 0 < Fintype.card κ) (hJ : J ⊆ S)
  (hx : ∀ j ∈ S, Measurable (Z j)) (hp : 0 ≤ P)
  (ha : ∀ j ∈ S, ∀ k, atomScale (Fintype.card κ) j * μ.real {ω | φ (Z j ω) = k} ≤ P)
  (he : ∑ j ∈ S \ J, inverseScale (Fintype.card κ) j ≤ R)
include H O q hd hJ hx hp ha he

omit [DecidableEq κ] in
theorem Joint.scaled_transfer (hF : UnitTest μ F) (a : ℕ → κ → ℤ) :
    ∑ j ∈ S, inverseScale (Fintype.card κ) j * ‖transferGap μ Z N F φ j (a j)‖^2 ≤
    transferPrice φ h δ B C D P K R := by
  have hh : Atoms μ r Z J φ (atomScale (Fintype.card κ)) P K :=
    ⟨fun _ _ ↦ atomScale_nonneg _ _,hp,q.positive.le,fun j hj ↦ ha j (hJ hj),
      fun _ hj k ↦ q.peak (O.range (hJ hj)) k⟩
  have hw := H.transfer hh hd q (fun _ hj ↦ O.range (hJ hj)) hF hJ
    (fun _ hj ↦ O.positive_time hj) hx O.meas
    (fun j hj ↦ ha j (mem_sdiff.mp hj).1)
    (fun _ hj k ↦ O.peak q (mem_sdiff.mp hj).1 k) he a
  refine le_trans (le_of_eq ?_) hw
  refine sum_congr rfl fun j hj ↦ ?_
  have hpos := scale_pos_time (d := Fintype.card κ) (O.positive_time hj)
  rw [inverseScale,transferGap,norm_mul,Complex.norm_real,Real.norm_of_nonneg hpos.le]
  field_simp

end
end
end PolynomialVisits
