module

public import PolynomialVisits.SignCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summed variation and uniform local discrepancy for both signs -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable (h : Carries E Z W f σ S)

include h in
theorem Carries.cell_sum (hj : j ∈ S) (b : ℝ) (ε : Bool) :
    Summable (tvError E Z W f σ b j ε) ∧
    variationNorm (tvError E Z W f σ b j ε) ≤
      (variationNorm (discrepancy E Z b W j) + variationNorm (discrepancy E Z b f j))/2 := by
  let u := discrepancy E Z b W j
  let v := discrepancy E Z b f j
  have hu : Summable u := discrepancy_sum ..
  have hv : Summable v := discrepancy_sum ..
  have hg (k : ℕ) : ‖tvError E Z W f σ b j ε k‖ ≤ (‖u k‖ + ‖v k‖)/2 := by
    rw [h.tv hj]
    exact split_le ..
  have hd := (hu.norm.add hv.norm).div_const 2
  have hs := Summable.of_norm_bounded hd hg
  refine ⟨hs,(hs.norm.tsum_le_tsum hg hd).trans_eq ?_⟩
  rw [tsum_div_const,hu.norm.tsum_add hv.norm]
  rfl

include h in
theorem Carries.total (hj : j ∈ S) (b : ℝ) :
    totalError E Z W f σ b j ≤ variationNorm (discrepancy E Z b W j) +
      variationNorm (discrepancy E Z b f j) := by
  rw [totalError,Fintype.sum_bool]
  linarith [(h.cell_sum hj b true).2,(h.cell_sum hj b false).2]

theorem total_nonneg (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ)
    (σ : ℕ → ℕ → Bool) (b : ℝ) (j : ℕ) : 0 ≤ totalError E Z W f σ b j :=
  sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _

theorem sup_sq {X : Type*} [Nonempty X] {u : X → ℂ} {a : ℝ}
    (hu : ∀ i, ‖u i‖^2 ≤ a) :
    (∀ i, ‖u i‖ ≤ ⨆ i, ‖u i‖) ∧ (⨆ i, ‖u i‖)^2 ≤ a := by
  have he (i) : ‖u i‖ ≤ √a := (le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (hu i))).mpr (hu i)
  have hb : BddAbove (Set.range fun i ↦ ‖u i‖) :=
    ⟨√a,by rintro _ ⟨i,rfl⟩; exact he i⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨fun i ↦ le_ciSup hb i,(pow_le_pow_left₀
    ((norm_nonneg (u x)).trans (le_ciSup hb x)) (ciSup_le he) 2).trans_eq
    (sq_sqrt ((sq_nonneg _).trans (hu x)))⟩

include h in
theorem Carries.max_sq (hj : j ∈ S) (hW : ∀ k, ‖localError E Z b W j k‖^2 ≤ Q)
    (hf : ∀ k, ‖localError E Z b f j k‖^2 ≤ R) :
    (∀ ε k, ‖peakError E Z W f σ b j ε k‖ ≤ maxError E Z W f σ b j) ∧
    maxError E Z W f σ b j ^ 2 ≤ (Q+R)/2 := by
  let u := fun x : Bool × ℕ ↦ peakError E Z W f σ b j x.1 x.2
  have he (x : Bool × ℕ) : ‖u x‖^2 ≤ (Q+R)/2 := by
    rw [show u x = _ from h.peak hj b x.1 x.2]
    exact (split_sq ..).trans (div_le_div_of_nonneg_right
      (add_le_add (hW _) (hf _)) (by norm_num))
  exact ⟨fun ε k ↦ (sup_sq he).1 (ε,k),(sup_sq he).2⟩

def Both (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ)
    (σ : ℕ → ℕ → Bool) (b : ℝ) (S : Finset ℕ) (C : ℝ) :=
  (∀ j ∈ S, ∀ ε k, ‖peakError E Z W f σ b j ε k‖ ≤ maxError E Z W f σ b j) ∧
  ∑ j ∈ S, (totalError E Z W f σ b j ^ 2 + maxError E Z W f σ b j ^ 2) / (j:ℝ) ≤ C

include h in
theorem Carries.both (hc : Controls E Z b S Q R)
    (hW : ∀ x ∈ E, ‖W x‖ ≤ 1) (hf : ∀ x ∈ E, ‖f x‖ ≤ 1) :
    Both E Z W f σ b S (4*Q + R) := by
  obtain ⟨hw,U,hu,hU⟩ := hc W hW
  obtain ⟨hg,V,hv,hV⟩ := hc f hf
  have he (j : ℕ) (hj : j ∈ S) := h.max_sq hj (hu j hj) (hv j hj)
  refine ⟨fun j hj ↦ (he j hj).1,?_⟩
  refine le_trans (b := 2 * (_ + _) + (_ + _) / 2) ?_ (le_trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hw hg) (by norm_num : (0:ℝ) ≤ 2))
      (div_le_div_of_nonneg_right (add_le_add hU hV) (by norm_num : (0:ℝ) ≤ 2))) (by linarith))
  rw [←sum_add_distrib,←sum_add_distrib,mul_sum,Finset.sum_div,←sum_add_distrib]
  refine sum_le_sum fun j hj ↦ ?_
  have hd := pow_le_pow_left₀ (total_nonneg ..) (h.total hj b) 2
  refine le_trans (div_le_div_of_nonneg_right (add_le_add (hd.trans
    (show _ ≤ 2 * (variationNorm (discrepancy E Z b W j)^2 +
      variationNorm (discrepancy E Z b f j)^2) by
        nlinarith [sq_nonneg (variationNorm (discrepancy E Z b W j) -
          variationNorm (discrepancy E Z b f j))])) (he j hj).2) (Nat.cast_nonneg _)) ?_
  exact le_of_eq (by ring)

end
end
end PolynomialVisits.Signs
