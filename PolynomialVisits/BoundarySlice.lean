module

public import PolynomialVisits.LevelDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Probability of visiting an individual model boundary point within the discrepancy -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Matching
open Filter Valuations Relative
open scoped Topology
variable {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    {μ : Ω → ℝ} {Y X : Ω → κ → ℤ} {D : Ω → ℝ} {k k' : κ → ℤ} {S : Finset (κ → ℤ)}
    {t d a U R C F W h : ℝ} {f : (κ → ℤ) → ℝ}

structure PathBound (μ : Ω → ℝ) (X Y : Ω → κ → ℤ) (D : Ω → ℝ) (U : ℝ) : Prop where
  wt : Weight μ
  cost : 0 ≤ U
  integer : ∀ z, ∃ n : ℕ, D z = n
  gap : ∀ z i, ((X z i - Y z i).natAbs:ℝ) ≤ U * D z

/-- X is the arithmetic side, Y the independent-prime side. -/
structure PointBound (μ : Ω → ℝ) (X Y : Ω → κ → ℤ) (D : Ω → ℝ)
    (U R t d C : ℝ) (k : κ → ℤ) (W : ℝ) : Prop where
  wt : 0 ≤ W
  size : 0 ≤ C
  drift : 0 ≤ R
  time : 1 ≤ t
  rate : 0 < d
  local_error : √t * |prob μ (fun z ↦ Y z = k) - W| ≤ C * W
  upper : prob μ (fun z ↦ X z = k) ≤ C * W
  tight : ∀ x : ℝ, 0 ≤ x → x ≤ t^2 → prob μ (fun z ↦ Y z = k ∧ x ≤ D z) ≤ C * W * loss d x
  shift : ∀ x : ℝ, 0 ≤ x → x ≤ t^2 → ∀ w ∈ shiftBox κ (U*x),
    prob μ (fun z ↦ Y z = k + w ∧ x ≤ D z) ≤ C * W * (exp (R*x) * loss d x)
  late : prob μ (fun z ↦ t^2 ≤ D z) ≤ C * W

variable (A : PathBound μ X Y D U) (P : PointBound μ X Y D U R t d C k W)

def incident (Y : Ω → κ → ℤ) (D : Ω → ℝ) (U : ℝ) (k : κ → ℤ) (z : Ω) :=
  Y z - k ∈ shiftBox κ (U*D z)

def stepCost (κ : Type*) [Fintype κ] (U R d : ℝ) :=
  (1+U)^Fintype.card κ * chargeCost (Fintype.card κ) d R

def edgePrice (κ : Type*) [Fintype κ] (U R d C : ℝ) :=
  C * (1 + stepCost κ U R d * expSeries (remainderRate (d/2)))

omit [DecidableEq κ] in
theorem stepCost_nonneg (κ : Type*) [Fintype κ] (hu : 0 ≤ U) (R : ℝ) (hd : 0 < d) :
    0 ≤ stepCost κ U R d := mul_nonneg (by positivity) (chargeCost_nonneg hd ..)

include A P in
theorem PointBound.incidence_at (hh : 0 ≤ h) (hh' : h ≤ t^2) :
    prob μ (fun z ↦ incident Y D U k z ∧ D z = h) ≤
      C * W * stepCost κ U R d * exp (-(remainderRate (d/2)*h)) := by
  let Z := fun w : κ → ℤ ↦ fun z ↦ Y z = k + w ∧ h ≤ D z
  have hu := A.cost
  have hv := P.wt
  have hc := P.size
  have he : prob μ (fun z ↦ incident Y D U k z ∧ D z = h) ≤
      ∑ w ∈ shiftBox κ (U*h), prob μ (Z w) := by
    refine le_trans (A.wt.mono ?_) (A.wt.finite_union _ Z)
    intro z hz
    refine ⟨Y z - k,?_,by rw [add_sub_cancel],hz.2.ge⟩
    rw [←hz.2]
    exact hz.1
  refine he.trans ((sum_le_sum (P.shift h hh hh')).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hl : 0 ≤ loss d h := (exp_pos _).le
  have he' : ((shiftBox κ (U*h)).card:ℝ) ≤
      (1+U)^Fintype.card κ * (2*h+1)^Fintype.card κ := by
    rw [←mul_pow]
    exact (shiftBox_card κ (by positivity)).trans (pow_le_pow_left₀ (by positivity)
      (by nlinarith) _)
  refine (mul_le_mul_of_nonneg_right he' (by positivity)).trans ?_
  have hd := charge_loss P.rate P.drift le_rfl (show 0 ≤ h from hh) (Fintype.card κ)
  have hz : loss (d/4) 0 = 1 := by simp [loss]
  rw [hz,mul_one] at hd
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ C*W*(1+U)^Fintype.card κ)) (le_of_eq ?_))
  · ring
  · unfold stepCost; ring

include A P in
theorem PointBound.incidence :
    prob μ (incident Y D U k) ≤ edgePrice κ U R d C * W := by
  let T := range (⌊t^2⌋₊+1)
  let Z := fun n : ℕ ↦ fun z ↦ incident Y D U k z ∧ D z = n
  refine le_trans (A.wt.union_le ?_) (le_trans (add_le_add P.late
    (A.wt.finite_union T Z)) ?_)
  · intro z hz
    obtain ⟨n,hn⟩ := A.integer z
    rcases le_total (t^2) (D z) with he|he
    · exact .inl he
    exact .inr ⟨n,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hn.ge.trans he))),hz,hn⟩
  have hh : ∑ n ∈ T, prob μ (Z n) ≤ C*W*stepCost κ U R d *
      expSeries (remainderRate (d/2)) := by
    refine le_trans (sum_le_sum (g := fun n : ℕ ↦ C*W*stepCost κ U R d *
      exp (-(remainderRate (d/2)*n))) fun n hn ↦ ?_) ?_
    · exact P.incidence_at A (Nat.cast_nonneg n)
        ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hn))).trans (Nat.floor_le (sq_nonneg t)))
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (expSeries_bound T (remainderRate_pos (half_pos P.rate)))
      (mul_nonneg (mul_nonneg P.size P.wt) (stepCost_nonneg κ A.cost R P.rate))
  exact (add_le_add le_rfl hh).trans (le_of_eq (by unfold edgePrice; ring))

include A in
theorem PathBound.cross (S : Finset (κ → ℤ)) :
    |prob μ (fun z ↦ X z ∈ S) - prob μ (fun z ↦ Y z ∈ S)| ≤
      ∑ k ∈ edge S, prob μ (incident Y D U k) := by
  let E := fun z ↦ ∃ k ∈ edge S, incident Y D U k z
  have he (z) (h : ¬(X z ∈ S ↔ Y z ∈ S)) : E z := by
    obtain ⟨k,hk,hb⟩ := crossing_either h
    exact ⟨k,hk,mem_shiftBox fun i ↦
      (Nat.cast_le.mpr (hb.le i)).trans (A.gap z i)⟩
  refine le_trans (abs_le.mpr ?_) (A.wt.finite_union (edge S) (incident Y D U))
  constructor
  · have hh := A.wt.union_le (H := fun z ↦ X z ∈ S) (K := E)
      (E := fun z ↦ Y z ∈ S) fun z hz ↦ or_iff_not_imp_left.mpr
        fun hn ↦ he z (fun h ↦ hn (h.mpr hz))
    change _ ≤ _ + prob μ (fun z ↦ ∃ k ∈ edge S, incident Y D U k z) at hh
    linarith
  · exact sub_le_iff_le_add'.mpr (A.wt.union_le (H := fun z ↦ Y z ∈ S) (K := E)
      (fun z hz ↦ or_iff_not_imp_left.mpr fun hn ↦ he z (fun h ↦ hn (h.mp hz))))

end Matching

end
end
end PolynomialVisits
