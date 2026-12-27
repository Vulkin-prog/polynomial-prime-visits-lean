module

public import PolynomialVisits.ChainLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local limits for triangular arrays of projected walks -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter Matrix
open scoped NNReal Topology
variable {Ω ι κ : Type*} [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {i j T d q : ℕ} {Y : ℕ → Ω → κ → ℤ}
    {K R C : ℝ} {m : κ → ℝ} {V : Matrix κ κ ℝ} {k : ℕ → κ → ℤ}

def scaled {κ : Type*} (m : κ → ℝ) (j : ℕ) (x : κ → ℤ) :=
  (√(j:ℝ))⁻¹ • ((j:ℝ) • m - toRealVec x)

def center [DecidableEq κ] (V : Matrix κ κ ℝ) := gaussValue V 0

def Central {κ : Type*} [Fintype κ] (m : κ → ℝ) (R : ℝ) (k : ℕ → κ → ℤ) (T : ℕ) :=
  ∀ j ∈ Icc 1 T, ‖(j:ℝ) • m - toRealVec (k j)‖ ≤ R

structure GaussianWalk [DecidableEq κ] (μ : Measure Ω) (T : ℕ) (Y : ℕ → Ω → κ → ℤ)
    (m : κ → ℝ) (V : Matrix κ κ ℝ) (K C : ℝ) : Prop
    extends Kernel μ T (Fintype.card κ) Y K where
  local_limit : ∀ ⦃i j⦄, i < j → j ≤ T → ∀ x,
    √(↑(j-i):ℝ) * |atomScale (Fintype.card κ) (j-i) * stepChance μ Y i j x -
        gaussValue V (scaled m (j-i) x)| ≤ C

theorem gaussian_walk [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M : ℕ}
    {φ : (ι → ℤ) →+ (κ → ℤ)} {b : ι → ℝ} {D B : ℝ} {l : κ → ι → ℤ}
    (H : Observations μ r N L M (Icc 1 T) b B D) (P : PoissonBounds φ B (2*D) K)
    (hl : Lifts φ l) (W : Walk μ T (modelAt φ N)) :
    GaussianWalk μ T (modelAt φ N) (realImage φ b) (diffusion φ b)
      K (gaussianPrice φ l B (2*D)) where
  toKernel := model_kernel H P W
  local_limit := fun _ _ hi hj x ↦ step_gaussian H hl hi hj x

theorem Central.increment (H : Central m R k T) (hi : i < j) (hj : j ≤ T) :
    ‖(↑(j-i):ℝ) • m - toRealVec (k j - startAt k i)‖ ≤ 2*R := by
  have hh := H j (mem_Icc.mpr ⟨by omega,hj⟩)
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · rw [Nat.sub_zero,show startAt k 0 = 0 from rfl,sub_zero]
    linarith [norm_nonneg ((j:ℝ) • m - toRealVec (k j))]
  · have hl := H i (mem_Icc.mpr ⟨hp,hi.le.trans hj⟩)
    have he : toRealVec (k j - k i) = toRealVec (k j) - toRealVec (k i) := by
      ext
      simp [toRealVec]
    rw [startAt_pos k hp,he,Nat.cast_sub hi.le,sub_smul,
      sub_sub_sub_comm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add hh hl)

variable [DecidableEq κ]

theorem center_eq (V : Matrix κ κ ℝ) :
    center V = 1 / (√(2*π)^Fintype.card κ * √V.det) := by
  simp [center,gaussValue]

theorem center_pos (hv : V.PosDef) : 0 < center V := by
  have hp := hv.det_pos
  rw [center_eq]
  positivity

theorem gaussValue_continuous (V : Matrix κ κ ℝ) : Continuous (gaussValue V) := by
  have hh : Continuous fun x ↦ V⁻¹ *ᵥ x := continuous_const.matrix_mulVec continuous_id
  exact (((continuous_id.dotProduct hh).neg.div_const 2).rexp).div_const _

variable {α : Type*} {l : Filter α} {n : α → ℕ} {x : α → κ → ℤ}

omit [DecidableEq κ] in
theorem scaled_small (hn : Tendsto n l atTop)
    (hx : ∀ᶠ z in l, ‖(n z:ℝ) • m - toRealVec (x z)‖ ≤ R) :
    Tendsto (fun z ↦ scaled m (n z) (x z)) l (𝓝 0) := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := R)).div_atTop ht)
  filter_upwards [hx] with z hz
  simp only [scaled,norm_smul,norm_inv,Real.norm_of_nonneg (sqrt_nonneg _),
    Function.comp_apply,div_eq_mul_inv]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hz (by positivity)

theorem gaussian_transition {p : α → ℝ} (hn : Tendsto n l atTop)
    (he : ∀ᶠ z in l, √(n z:ℝ) * |p z - gaussValue V (scaled m (n z) (x z))| ≤ C)
    {A : ℝ} (h : Tendsto (fun z ↦ gaussValue V (scaled m (n z) (x z))) l (𝓝 A)) :
    Tendsto p l (𝓝 A) := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hh : Tendsto (fun z ↦ p z - gaussValue V (scaled m (n z) (x z))) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop ht)
    filter_upwards [he,hn.eventually (eventually_gt_atTop 0)] with z hz hp
    rw [Real.norm_eq_abs]
    exact (le_div_iff₀ (by dsimp; positivity)).mpr ((mul_comm ..).trans_le hz)
  simpa only [sub_add_cancel,zero_add] using hh.add h

end Occupation

end
end
end PolynomialVisits
