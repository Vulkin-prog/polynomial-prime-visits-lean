module

public import PolynomialVisits.RecordAppend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting off the last observation of an ordered word -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q : ℕ} {ι : Type*} {x : Fin q → ℝ} {u t : ℝ}
variable {D : ι → ι → ℝ} {c : ι → ℝ} {b : Fin q → ι} {a : ι}
    {h L : ι → ℝ → ℝ} {H B : ℝ}

structure Terminal (L : ι → ℝ → ℝ) (B : ℝ) : Prop where
  size : 0 ≤ B
  measurable : ∀ a, Measurable (L a)
  range : ∀ a, ∀ u ∈ Set.Ioo (0:ℝ) 1, ‖L a u‖ ≤ B

theorem terminal_one (ι : Type*) : Terminal (fun _ : ι ↦ fun _ ↦ 1) 1 :=
  ⟨zero_le_one,fun _ ↦ measurable_const,fun _ _ _ ↦ by simp⟩

def lastWeight (c : ι → ℝ) (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ)
    (b : Fin (q+1) → ι) (x : Fin (q+1) → ℝ) :=
  recordWeight c D h b x * L (b (Fin.last q)) (summit x (Fin.last q))

theorem last_integrable (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ)
    (hh : Probe h H) (hl : Terminal L B)
    (b : Fin (q+1) → ι) (ht : t ≤ 1) : IntegrableOn (lastWeight c D h L b) (cube (q+1) t) := by
  refine IntegrableOn.of_bound (cube_finite _ _)
    ((weight_measurable c D hh b).mul
      ((hl.measurable _).comp (measurable_summit (Fin.last q)))).aestronglyMeasurable
    (H^(q+1)*B) ?_
  filter_upwards [ae_restrict_mem (cube_meas (q+1) t)] with x hx
  have he := cube_sub ht hx
  rw [lastWeight,norm_mul]
  exact mul_le_mul (weight_bound hc D hh b he) (hl.range _ _ (summit_inside he _))
    (norm_nonneg _) (pow_nonneg hh.size _)

def fresh (c : ι → ℝ) (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ) (b : Fin (q+1) → ι) :=
  {x | IsRecord x (Fin.last q)}.indicator (lastWeight c D h L b)

def shortPart (c : ι → ℝ) (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ) (b : Fin (q+1) → ι) :=
  {x | IsRecord x (Fin.last q)}ᶜ.indicator (lastWeight c D h L b)

theorem last_split (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ)
    (hh : Probe h H) (hl : Terminal L B)
    (b : Fin (q+1) → ι) (ht : t ≤ 1) :
    (∫ x in cube (q+1) t, lastWeight c D h L b x) =
    (∫ x in cube (q+1) t, fresh c D h L b x) +
    ∫ x in cube (q+1) t, shortPart c D h L b x := by
  have hi := last_integrable hc D hh hl b ht
  have hm := measurable_record (Fin.last q)
  unfold fresh shortPart
  rw [← integral_add (hi.indicator hm) (hi.indicator hm.compl)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ {y | IsRecord y (Fin.last q)} <;> simp only [Set.indicator,Set.mem_compl_iff,hx]
    <;> simp

def bonus (c : ι → ℝ) (h L : ι → ℝ → ℝ) (a : ι) (u : ℝ) := c a * h a u * L a u

theorem fresh_eval (c : ι → ℝ) (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ) (b : Fin q → ι)
    (a : ι) (hx : x ∈ cube q t) (u : ℝ) :
    fresh c D h L (append b a) (append x u) =
    (cube q u).indicator (fun z ↦ recordWeight c D h b z * bonus c h L a u) x := by
  have he : IsRecord (append x u) (Fin.last q) ↔ x ∈ cube q u := by
    rw [record_last,mem_cube]
    exact ⟨fun h i ↦ ⟨(mem_cube.mp hx i).1,h i⟩,fun h i ↦ (h i).2⟩
  rw [fresh]
  by_cases hr : IsRecord (append x u) (Fin.last q)
  · rw [Set.indicator_of_mem (show append x u ∈ {y | IsRecord y (Fin.last q)} from hr),
      Set.indicator_of_mem (he.mp hr),lastWeight,weight_append,factor,gateAt,
      ite_eq_left hr,hr.eq,append_last,append_last,bonus]
    ring
  · rw [Set.indicator_of_notMem (show append x u ∉ {y | IsRecord y (Fin.last q)} from hr),
      Set.indicator_of_notMem (mt he.mpr hr)]

theorem short_eval (c : ι → ℝ) (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ) (b : Fin (q+1) → ι)
    (a : ι) (x : Fin (q+1) → ℝ) (u : ℝ) :
    let v := summit x (Fin.last q)
    let e := D (b (Fin.last q)) a
    shortPart c D h L (append b a) (append x u) =
      (Set.Ioc ((1-e)*v) v).indicator (fun _ ↦ recordWeight c D h b x * h a v * L a v) u := by
  dsimp only
  unfold shortPart
  by_cases hu : u ≤ summit x (Fin.last q)
  · have hr := mt record_iff.mp hu.not_gt
    rw [Set.indicator_of_mem (show append x u ∈ {y | IsRecord y (Fin.last (q+1))}ᶜ from hr),
      lastWeight,weight_append,factor,gateAt,ite_eq_right hr,summit_short hu,prev_last,
      append_last,append_last]
    by_cases he : (1 - D (b (Fin.last q)) a) * summit x (Fin.last q) < u
    · rw [ite_eq_left he,Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨he,hu⟩),mul_one]
    · rw [ite_eq_right he,Set.indicator_of_notMem (show u ∉ Set.Ioc ((1-D (b (Fin.last q)) a)*summit x (Fin.last q)) (summit x (Fin.last q)) from fun hz ↦ he hz.1)]
      ring
  · have hr := record_iff.mpr (lt_of_not_ge hu)
    rw [Set.indicator_of_notMem (show append x u ∉ {y | IsRecord y (Fin.last (q+1))}ᶜ from
      fun hz ↦ hz hr),Set.indicator_of_notMem (show u ∉ Set.Ioc ((1-D (b (Fin.last q)) a)*summit x (Fin.last q)) (summit x (Fin.last q)) from fun hz ↦ hu hz.2)]

end Occupation

end
end
end PolynomialVisits
