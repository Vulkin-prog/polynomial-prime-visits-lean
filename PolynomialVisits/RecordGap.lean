module

public import PolynomialVisits.LogMesh
public import PolynomialVisits.ChainLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Records of the logarithmic gaps and the scale of the running time -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q T : ℕ} {x : Fin q → ℝ} {i j : Fin q} {u v : ℝ}

def IsRecord (x : Fin q → ℝ) (i : Fin q) := ∀ j < i, x j < x i

def summit (x : Fin q → ℝ) (i : Fin q) :=
  (Iic i).sup' ⟨i,mem_Iic.mpr le_rfl⟩ x

theorem le_summit (x : Fin q → ℝ) (h : j ≤ i) : x j ≤ summit x i :=
  le_sup' x (mem_Iic.mpr h)

theorem summit_at (x : Fin q → ℝ) (i : Fin q) : ∃ j ≤ i, summit x i = x j := by
  obtain ⟨j,hj,h⟩ := exists_mem_eq_sup' (s := Iic i) ⟨i,mem_Iic.mpr le_rfl⟩ x
  exact ⟨j,mem_Iic.mp hj,h⟩

theorem summit_inside (hx : x ∈ interior q) (i : Fin q) : 0 < summit x i ∧ summit x i < 1 := by
  obtain ⟨j,_,hj⟩ := summit_at x i
  rw [hj]
  exact mem_interior.mp hx j

theorem IsRecord.eq (h : IsRecord x i) : summit x i = x i := by
  refine le_antisymm (sup'_le _ _ ?_) (le_summit _ le_rfl)
  intro j hj
  rcases (mem_Iic.mp hj).eq_or_lt with rfl | hl
  · exact le_rfl
  · exact (h j hl).le

theorem below_summit (hx : Function.Injective x) (h : ¬ IsRecord x i) :
    x i < summit x i := by
  unfold IsRecord at h
  push Not at h
  obtain ⟨j,hj,hl⟩ := h
  exact (hl.lt_of_ne (hx.ne hj.ne')).trans_le (le_summit x hj.le)

theorem measurable_summit (i : Fin q) : Measurable fun x ↦ summit x i := by
  have he : (fun x ↦ summit x i) = (Iic i).sup' ⟨i,mem_Iic.mpr le_rfl⟩
      (fun j (x : Fin q → ℝ) ↦ x j) := by
    funext x
    exact (Finset.sup'_apply (C := fun _ : Fin q → ℝ ↦ ℝ) (s := Iic i)
      ⟨i,mem_Iic.mpr le_rfl⟩ (fun j y ↦ y j) x).symm
  rw [he]
  exact Finset.measurable_sup' _ fun j _ ↦ measurable_pi_apply j

theorem measurable_record (i : Fin q) : MeasurableSet {x | IsRecord x i} := by
  simp only [IsRecord,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

def whenAt (x : Fin q → ℝ) (i : Fin q) (T : ℕ) := arrival (logGap T ∘ x) i

def beforeAt (x : Fin q → ℝ) (i : Fin q) (T : ℕ) := prior (arrival (logGap T ∘ x)) i

theorem when_eq (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :
    whenAt x i T = beforeAt x i T + logGap T (x i) :=
  (arrival_add (logGap T ∘ x) i).symm

theorem when_asymp (hx : x ∈ interior q) (hd : Function.Injective x) (i : Fin q) :
    Tendsto (fun T ↦ (whenAt x i T:ℝ) / exp (summit x i * logSpan T)) atTop (𝓝 1) := by
  obtain ⟨j,hj,he⟩ := summit_at x i
  have hh (k : Fin q) (hk : k ∈ Iic i) :
      Tendsto (fun T ↦ (logGap T (x k):ℝ) / exp (summit x i * logSpan T)) atTop
        (𝓝 (if k = j then 1 else 0)) := by
    split
    next h =>
      rw [h,he]
      exact logGap_asymp (mem_interior.mp hx j).1
    next h =>
      exact logGap_small ((le_summit x (mem_Iic.mp hk)).lt_of_ne
        (he.symm ▸ hd.ne h))
  simpa only [whenAt,arrival,Nat.cast_sum,Function.comp_apply,sum_div,
    sum_ite_eq',ite_eq_left (mem_Iic.mpr hj)] using tendsto_finsetSum (Iic i) hh

theorem when_pos (hx : x ∈ interior q) (i : Fin q) : Tendsto (whenAt x i) atTop atTop :=
  tendsto_atTop_mono (fun T ↦ by rw [when_eq]; exact Nat.le_add_left ..)
    (logGap_tendsto (mem_interior.mp hx i).1)

theorem before_asymp (hx : x ∈ interior q) (hd : Function.Injective x) (i : Fin q) :
    Tendsto (fun T ↦ (beforeAt x i T:ℝ) / exp (summit x i * logSpan T)) atTop
      (𝓝 (if IsRecord x i then 0 else 1)) := by
  have he : Tendsto (fun T ↦ (logGap T (x i):ℝ) / exp (summit x i * logSpan T))
      atTop (𝓝 (if IsRecord x i then 1 else 0)) := by
    split
    next h =>
      rw [h.eq]
      exact logGap_asymp (mem_interior.mp hx i).1
    next h => exact logGap_small (below_summit hd h)
  have hh := (when_asymp hx hd i).sub he
  rw [show (1:ℝ) - (if IsRecord x i then 1 else 0) = (if IsRecord x i then 0 else 1) by
    split <;> simp] at hh
  exact hh.congr fun T ↦ by simp [when_eq,add_div]

theorem record_small (hx : x ∈ interior q) (hd : Function.Injective x) (hr : IsRecord x i) :
    Tendsto (fun T ↦ (beforeAt x i T:ℝ) / logGap T (x i)) atTop (𝓝 0) := by
  have he := before_asymp hx hd i
  rw [hr.eq,ite_eq_left hr] at he
  have hh := he.div (logGap_asymp (mem_interior.mp hx i).1) one_ne_zero
  rw [zero_div] at hh
  exact hh.congr fun _ ↦ div_div_div_cancel_right₀ (exp_pos _).ne' _ _

theorem short_small (hx : x ∈ interior q) (hd : Function.Injective x) (hr : ¬IsRecord x i) :
    Tendsto (fun T ↦ (logGap T (x i):ℝ) / beforeAt x i T) atTop (𝓝 0) := by
  have he := before_asymp hx hd i
  rw [ite_eq_right hr] at he
  have hh := (logGap_small (below_summit hd hr)).div he one_ne_zero
  rw [zero_div] at hh
  exact hh.congr fun _ ↦ div_div_div_cancel_right₀ (exp_pos _).ne' _ _

theorem before_large (hx : x ∈ interior q) (hd : Function.Injective x) (hr : ¬IsRecord x i) :
    Tendsto (fun T ↦ (beforeAt x i T:ℝ)) atTop atTop := by
  have he := before_asymp hx hd i
  rw [ite_eq_right hr] at he
  have hh := he.pos_mul_atTop one_pos (tendsto_exp_atTop.comp
    (span_limit.const_mul_atTop (summit_inside hx i).1))
  exact hh.congr fun _ ↦ div_mul_cancel₀ _ (exp_pos _).ne'

end Occupation

end
end
end PolynomialVisits
