module

public import PolynomialVisits.LastRecord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Evaluating the last-gap integrals in both possible orders -/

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

def piece (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (b : Fin q → ι) (t : ℝ) :=
  ∫ x in cube q t, recordWeight c D h b x

theorem piece_meas (c : ι → ℝ) (D : ι → ι → ℝ) (hh : Probe h H)
    (b : Fin q → ι) : Measurable (piece c D h b) := by
  let G (t : ℝ) (x : Fin q → ℝ) := (cube q t).indicator (recordWeight c D h b) x
  have he : piece c D h b = fun t ↦ ∫ x, G t x := by
    funext t
    rw [piece,← integral_indicator (cube_meas q t)]
  rw [he]
  have hs : MeasurableSet {z : ℝ × (Fin q → ℝ) | z.2 ∈ cube q z.1} := by
    simp only [mem_cube,Set.ofPred_forall,Set.ofPred_and]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)).inter
        (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
  have hm : Measurable (Function.uncurry G) := by
    exact Measurable.ite hs ((weight_measurable c D hh b).comp measurable_snd) measurable_const
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem piece_bound (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ) (hh : Probe h H)
    (b : Fin q → ι) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖piece c D h b t‖ ≤ H^q := by
  have he := norm_setIntegral_le_of_norm_le_const (f := recordWeight c D h b)
    (cube_finite q t) fun _ hx ↦ weight_bound hc D hh b (cube_sub ht.2 hx)
  rw [cube_vol _ ht.1] at he
  exact he.trans (mul_le_of_le_one_right (pow_nonneg hh.size _) (pow_le_one₀ ht.1 ht.2))

theorem fresh_integral (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ)
    (hh : Probe h H) (hl : Terminal L B)
    (b : Fin q → ι) (a : ι) (ht : t ≤ 1) :
    (∫ x in cube (q+1) t, fresh c D h L (append b a) x) =
    ∫ u in Set.Ioo 0 t, piece c D h b u * bonus c h L a u := by
  have hi := last_integrable hc D hh hl (append b a) ht
  rw [cube_integral (F := fresh c D h L (append b a)) (hi.indicator (measurable_record _))]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have he := setIntegral_congr_fun (μ := volume) (cube_meas q t)
    (f := fun x ↦ fresh c D h L (append b a) (append x u))
    (g := (cube q u).indicator (fun z ↦ recordWeight c D h b z * bonus c h L a u))
    (fun _ hx ↦ fresh_eval c D h L b a hx u)
  rw [he,setIntegral_indicator (cube_meas q u),Set.inter_eq_self_of_subset_right (cube_mono hu.2.le),
    integral_mul_const,piece]

def follow (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ) (a b : ι) (v : ℝ) :=
  v * D b a * h a v * L a v

theorem short_integral (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hd : ∀ a b, 0 ≤ D a b ∧ D a b ≤ 1)
    (hh : Probe h H) (hl : Terminal L B)
    (b : Fin (q+1) → ι) (a : ι) (ht : t ≤ 1) :
    (∫ x in cube (q+2) t, shortPart c D h L (append b a) x) =
    ∫ x in cube (q+1) t, lastWeight c D h (follow D h L a) b x := by
  have hi := last_integrable hc D hh hl (append b a) ht
  rw [cube_integral_rev (F := shortPart c D h L (append b a))
    (hi.indicator (measurable_record _).compl)]
  refine setIntegral_congr_fun (cube_meas _ t) fun x hx ↦ ?_
  have hv := cube_summit hx (Fin.last q)
  have he := hd (b (Fin.last q)) a
  let v := summit x (Fin.last q)
  let e := D (b (Fin.last q)) a
  have hs : Set.Ioc ((1-e)*v) v ⊆ Set.Ioo 0 t :=
    fun u hu ↦ ⟨(mul_nonneg (sub_nonneg.mpr he.2) hv.1.le).trans_lt hu.1,hu.2.trans_lt hv.2⟩
  simp_rw [short_eval]
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right hs,
    setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,
    show v-(1-e)*v = v*e by ring,max_eq_left (mul_nonneg hv.1.le he.1),lastWeight,follow]
  ring

theorem short_first (c : ι → ℝ) (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ)
    (b : Fin 1 → ι) (t : ℝ) : (∫ x in cube 1 t, shortPart c D h L b x) = 0 := by
  have he (x : Fin 1 → ℝ) : IsRecord x (Fin.last 0) := fun j hj ↦ by
    rw [Fin.lt_def,Fin.val_last] at hj
    omega
  have hz : shortPart c D h L b = 0 := by
    funext x
    exact Set.indicator_of_notMem (show x ∉ {y | IsRecord y (Fin.last 0)}ᶜ from
      fun hm ↦ hm (he x)) _
  simp [hz]

end Occupation

end
end
end PolynomialVisits
