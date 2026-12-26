module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elementary polynomial height bounds in many integral shifts -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι J : Type*} {P : ι → ℤ[X]} {s : ι → ℤ} {C L : ℝ} {F G : (ι → ℤ) → ℤ}

def ShiftBound (s : ι → ℤ) (C L : ℝ) :=
  ∀ i, |(s i:ℝ)| ≤ exp (C*L)

def Controlled (C : ℝ) (F : (ι → ℤ) → ℤ) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {s}, ShiftBound s C L → |(F s:ℝ)| ≤ exp (D*L)

theorem Controlled.const (C : ℝ) (a : ℤ) :
    Controlled (ι := ι) C (fun _ ↦ a) := by
  refine ⟨|(a:ℝ)|,abs_nonneg _,fun {L} hL {_} _ ↦ ?_⟩
  exact (le_mul_of_one_le_right (abs_nonneg _) hL).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem Controlled.coord (hc : 0 ≤ C) (i : ι) : Controlled C (fun s ↦ s i) :=
  ⟨C,hc,fun {_} _ {_} hs ↦ hs i⟩

theorem Controlled.mul (hf : Controlled C F) (hg : Controlled C G) :
    Controlled C (fun s ↦ F s * G s) := by
  obtain ⟨D,hD,hf⟩ := hf
  obtain ⟨E,hE,hg⟩ := hg
  refine ⟨D+E,add_nonneg hD hE,fun {L} hL {s} hs ↦ ?_⟩
  rw [Int.cast_mul,abs_mul,add_mul,exp_add]
  exact mul_le_mul (hf hL hs) (hg hL hs) (abs_nonneg _) (exp_pos _).le

theorem Controlled.add (hf : Controlled C F) (hg : Controlled C G) :
    Controlled C (fun s ↦ F s + G s) := by
  obtain ⟨D,hD,hf⟩ := hf
  obtain ⟨E,hE,hg⟩ := hg
  refine ⟨D+E+1,by positivity,fun {L} hL {s} hs ↦ ?_⟩
  have hh : 0 < L := by linarith
  have ha := (hf hL hs).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) hh.le))
  have hb := (hg hL hs).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) hh.le))
  rw [Int.cast_add,add_mul,one_mul,exp_add]
  have h₂ : (2:ℝ) ≤ exp L := by linarith [add_one_le_exp L]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans
    (by linarith [mul_le_mul_of_nonneg_left h₂ (exp_pos ((D+E)*L)).le]))

theorem Controlled.power (hf : Controlled C F) (n : ℕ) :
    Controlled C (fun s ↦ F s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Controlled.const (ι := ι) C 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Controlled.prod {f : J → (ι → ℤ) → ℤ} (T : Finset J)
    (h : ∀ i, Controlled C (f i)) : Controlled C (fun s ↦ ∏ i ∈ T, f i s) := by
  induction T using Finset.induction_on with
  | empty => simpa only [prod_empty] using (Controlled.const (ι := ι) C 1)
  | @insert i T hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem Controlled.sum {f : J → (ι → ℤ) → ℤ} (T : Finset J)
    (h : ∀ i, Controlled C (f i)) : Controlled C (fun s ↦ ∑ i ∈ T, f i s) := by
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Controlled.const (ι := ι) C 0)
  | @insert i T hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem Controlled.eval (hc : 0 ≤ C) (i : ι) (f : ℤ[X]) :
    Controlled C (fun s ↦ f.eval (s i)) := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_self f.natDegree)]
  exact Controlled.sum (f := fun n s ↦ f.coeff n * s i ^ n) _
    fun n ↦ (Controlled.const _ _).mul ((Controlled.coord hc i).power n)

end
end
end PolynomialVisits.Valuations
