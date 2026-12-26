module

public import PolynomialVisits.LatticeVariation
public import PolynomialVisits.FourthPoisson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Total variation of the Poisson law and its coordinate differences -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t u : ι → ℝ≥0} {H D : ℝ} {j : ℕ}

theorem poisson_variation (ht : ∀ i, 0 < (t i:ℝ)) (u : ι → ℝ≥0) :
    Variation (qC t - qC u) (√(exp (reverseCost u t) - 1)) := by
  refine lattice_variation ht (fun x hx ↦ ?_) (fun T ↦ ?_)
  · simp [qC_outside t x hx,qC_outside u x hx]
  have h := ((poissonWeight_second ht u).sub ((poissonWeight_hasSum u).mul_left 2)).add
    (poissonWeight_hasSum t)
  rw [show (2:ℝ)*1 = 2 by norm_num, show exp (sharpCost t (displacementRate t u)) - 2 + 1 =
    exp (sharpCost t (displacementRate t u)) - 1 by ring] at h
  have he : HasSum (fun x ↦ ‖((qC t - qC u) ∘ asInt) x‖^2 / poissonWeight t x)
      (exp (reverseCost u t) - 1) := by
    rw [reverseCost_eq]
    refine h.congr_fun fun x ↦ ?_
    simp only [Function.comp_apply,Pi.sub_apply,qC,qMass_asInt,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hp := poissonWeight_pos ht x
    field_simp
    ring
  exact (he.summable.sum_le_tsum T (fun x _ ↦ div_nonneg (sq_nonneg _)
    (poissonWeight_nonneg _ _))).trans_eq he.tsum_eq

theorem delta_variation_poisson [DecidableEq ι] (ht : ∀ i, 0 < (t i:ℝ)) (i : ι) :
    Variation (delta i (qC t)) (√(1 / (t i:ℝ))) := by
  refine lattice_variation ht (fun x hx ↦ ?_) (fun T ↦ ?_)
  · have hh : x - Pi.single i 1 ∉ Set.range asInt := by
      intro he
      apply hx
      apply asInt_range
      intro a
      have ha : 0 ≤ (x - (Pi.single i 1 : ι → ℤ)) a := by
        obtain ⟨y,hy⟩ := he
        rw [← hy]
        exact Int.natCast_nonneg _
      rw [Pi.sub_apply] at ha
      exact le_trans (by by_cases haz : a = i <;> simp [haz]) (sub_nonneg.mp ha)
    simp [delta,qC_outside t _ hx,qC_outside t _ hh]
  have he : HasSum (fun x ↦ ‖(delta i (qC t) ∘ asInt) x‖^2 / poissonWeight t x)
      (1 / (t i:ℝ)) := by
    have hh := GridMean.mul (1/(t i:ℝ)^2) (GridMean.central_two t i)
    have hti := ht i
    rw [show 1/(t i:ℝ) = 1/(t i:ℝ)^2 * t i by field_simp]
    refine HasSum.congr_fun hh fun x ↦ ?_
    simp only [Function.comp_apply,delta,qC,shifted_asInt hti,qMass_asInt,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs, GridMean.z]
    have hp := poissonWeight_pos ht x
    field_simp
  exact (he.summable.sum_le_tsum T (fun x _ ↦ div_nonneg (sq_nonneg _)
    (poissonWeight_nonneg _ _))).trans_eq he.tsum_eq

def meanPrice (d : ℕ) (D H : ℝ) :=
  exp (shiftPrice d D H) * shiftPrice d D H

theorem poisson_variation_bound (hj : 0 < j) (hH : 0 < H)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (hd : ∀ i, |(t i:ℝ) - u i| ≤ D) :
    Variation (qC t - qC u) (√(meanPrice (Fintype.card ι) D H / j)) := by
  let a := reverseCost u t
  let b := shiftPrice (Fintype.card ι) D H
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have ha : 0 ≤ a := sharpCost_nonneg _ _
  have hab : a ≤ b / j := reverse_estimate hH hp hd ht
  have hb : b / j ≤ b := div_le_self (by unfold b shiftPrice; positivity)
    (by exact_mod_cast hj)
  refine (poisson_variation (t := t) (fun i ↦ lt_of_lt_of_le (by positivity) (ht i)) u).mono
    (sqrt_le_sqrt ?_)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (exp_pos a).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  change exp a - 1 ≤ exp b * b / j
  rw [mul_div_assoc]
  exact le_trans (show exp a - 1 ≤ exp a * a by linarith)
    (mul_le_mul (exp_le_exp.mpr (hab.trans hb)) hab ha (exp_pos _).le)

theorem correction_variation [DecidableEq ι] {C : ℝ} {v : ι → ℂ}
    (hj : 0 < j) (hH : 0 < H) (hC : 0 ≤ C)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (hv : ∀ i, ‖v i‖ ≤ C) :
    Variation (correction t v) (Fintype.card ι * (C * √(1/(H*j)))) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have hh (i : ι) : 0 < (t i:ℝ) := lt_of_lt_of_le (by positivity) (ht i)
  have he (i : ι) (_ : i ∈ (univ : Finset ι)) :
      Variation (fun x ↦ v i * delta i (qC t) x) (C * √(1/(H*j))) := by
    refine ((delta_variation_poisson hh i).scale (v i)).mono ?_
    exact mul_le_mul (hv i) (sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) (ht i)))
      (sqrt_nonneg _) hC
  have ha := Variation.sum he
  rw [sum_const,card_univ,nsmul_eq_mul] at ha
  exact ha

end
end
end PolynomialVisits
