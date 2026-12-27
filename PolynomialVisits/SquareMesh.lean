module

public import PolynomialVisits.GapMesh
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-dimensional gaps from the square of a Lebesgue coordinate -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {q d i j T : ℕ} {g : Fin q → ℕ} {x : Fin q → ℝ}
    {f : (Fin q → ℕ) → ℝ} {a : ℕ → ℝ → ℕ} {b c : ℕ → ℝ} {C : ℝ}

def squareGap (T : ℕ) (u : ℝ) := ⌊(T:ℝ) * u^2⌋₊ + 1
def squareFix (j : ℕ) := (1 + √(1 - 1/(j:ℝ))) / 2

theorem square_le (ht : 0 < T) (u : ℝ) (j : ℕ) :
    squareGap T u ≤ j ↔ |u| < √(j:ℝ) / √(T:ℝ) := by
  rw [← sqrt_div (Nat.cast_nonneg _),lt_sqrt (abs_nonneg _),sq_abs,
    lt_div_iff₀ (by positivity),mul_comm]
  exact Nat.floor_lt (by positivity : 0 ≤ (T:ℝ) * u^2)

theorem square_cell (ht : 0 < T) (hj : 0 < j) :
    volume.real (squareGap T ⁻¹' {j}) = 2 * (√(j:ℝ) - √((j:ℝ)-1)) / √(T:ℝ) := by
  let r (i : ℕ) := √(i:ℝ) / √(T:ℝ)
  let A (i : ℕ) := Set.Ioo (-r i) (r i)
  have he (u : ℝ) (i : ℕ) : u ∈ A i ↔ squareGap T u ≤ i :=
    (abs_lt (a := u) (b := r i)).symm.trans (square_le ht u i).symm
  have hh : squareGap T ⁻¹' {j} = A j \ A (j-1) := by
    ext u
    rw [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_sdiff,he,he]
    omega
  have hm : A (j-1) ⊆ A j := fun u hu ↦
    (he u j).mpr (((he u _).mp hu).trans (Nat.sub_le ..))
  have hv (i : ℕ) : volume.real (A i) = 2 * r i := by
    have hr : 0 ≤ r i := by unfold r; positivity
    unfold A
    rw [volume_real_Ioo,max_eq_left (by linarith)]
    ring
  rw [hh,measureReal_sdiff hm measurableSet_Ioo measure_Ioo_lt_top.ne,hv,hv]
  dsimp only [r]
  rw [Nat.cast_sub hj,Nat.cast_one]
  ring

theorem square_mesh : Mesh 1 squareGap (fun T ↦ √(T:ℝ)) squareFix := by
  constructor
  · intro T
    unfold squareGap
    fun_prop
  · intro T ht u hu
    have h := (square_le ht _ _).mp (mem_Icc.mp hu).2
    rw [div_self (by positivity : √(T:ℝ) ≠ 0)] at h
    exact h.le
  · intro T ht j hj
    have hp : 0 < j := (mem_Icc.mp hj).1
    have hp' : (1:ℝ) ≤ j := by exact_mod_cast hp
    rw [square_cell ht hp,squareFix,show 1 - 1 / (j:ℝ) = ((j:ℝ)-1) / j by
      field_simp,sqrt_div (sub_nonneg.mpr hp'),atomScale,pow_one]
    have hn : 0 < √(j:ℝ) := by positivity
    field_simp
    nlinarith [sq_sqrt (Nat.cast_nonneg j),sq_sqrt (sub_nonneg.mpr hp')]
  · intro j hj
    have h : √(1 - 1/(j:ℝ)) ≤ 1 := Real.sqrt_le_one.mpr (by simp)
    rw [squareFix,abs_of_nonneg (by positivity)]
    linarith
  · have hh := ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).sqrt).div_const 2
    norm_num at hh
    unfold squareFix
    simpa only [one_div] using hh

theorem square_tendsto {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun T ↦ squareGap T u) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) (tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero hu)))

theorem square_asymp (u : ℝ) :
    Tendsto (fun T ↦ (squareGap T u:ℝ) / T) atTop (𝓝 (u^2)) := by
  have hh : Tendsto (fun T : ℕ ↦ u^2 + 1/(T:ℝ)) atTop (𝓝 (u^2)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := u^2)).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T ht
    rw [le_div_iff₀ (by positivity),squareGap,Nat.cast_add,Nat.cast_one,mul_comm]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop 0] with T ht
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),
      squareGap,Nat.cast_add,Nat.cast_one,mul_comm (u^2)]
    exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem square_inside (hx : ∑ i, (x i)^2 < 1) :
    ∀ᶠ T in atTop, squareGap T ∘ x ∈ simplex q T := by
  have h := tendsto_finsetSum univ fun i _ ↦ square_asymp (x i)
  filter_upwards [h.eventually (gt_mem_nhds hx),eventually_gt_atTop 0] with T ht hT
  rw [← sum_div,div_lt_iff₀ (by positivity),one_mul,← Nat.cast_sum] at ht
  exact mem_simplex.mpr ⟨fun _ ↦ Nat.succ_pos _,(Nat.cast_lt.mp ht).le⟩

theorem square_outside (hx : 1 ≤ ∑ i, (x i)^2) :
    squareGap T ∘ x ∉ simplex q T := by
  intro h
  have h' := (mem_simplex.mp h).2
  have hn : (univ : Finset (Fin q)).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hx
    exact one_pos.not_ge hx
  have he : (T:ℝ) * (∑ i, (x i)^2) < ∑ i, ((squareGap T (x i)):ℝ) := by
    rw [mul_sum]
    refine sum_lt_sum_of_nonempty hn fun i _ ↦ ?_
    rw [squareGap,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  rw [← Nat.cast_sum] at he
  exact (not_lt_of_ge ((Nat.cast_le.mpr h').trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hx))) he

end Occupation

end
end
end PolynomialVisits
