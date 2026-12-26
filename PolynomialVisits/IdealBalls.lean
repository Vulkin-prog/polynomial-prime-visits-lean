module

public import PolynomialVisits.NormBalls
public import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear growth of the number of integral ideals -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def idealBall (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) n).toFinset.image Subtype.val

theorem idealBall_ball (n : ℕ) : Ball absNorm n (idealBall K n) := by
  constructor
  intro I
  rw [idealBall,mem_image]
  constructor
  · rintro ⟨J,hJ,rfl⟩
    exact ⟨absNorm_pos_of_nonZeroDivisors J,by simpa using hJ⟩
  · rintro ⟨hi,hl⟩
    exact ⟨⟨I,absNorm_pos_iff_mem_nonZeroDivisors.mp hi⟩,
      by simpa using hl,rfl⟩

theorem idealBall_count :
    Tendsto (fun n : ℕ ↦ ((idealBall K n).card:ℝ) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr ?_
  intro n
  simp only [Function.comp_apply,Nat.cast_le,idealBall, card_image_of_injective _ Subtype.val_injective]
  congr 2
  exact (Nat.card_coe_set_eq {I : (Ideal (𝓞 K))⁰ | absNorm I.val ≤ n}).trans
    (Set.ncard_eq_toFinset_card _ (Ring.HasFiniteQuotients.finite_absNorm_le₀ _))

theorem idealBall_linear :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      c * n ≤ ((idealBall K n).card:ℝ) ∧ ((idealBall K n).card:ℝ) ≤ C * n := by
  let r := dedekindZeta_residue K
  have hr : 0 < r := dedekindZeta_residue_pos K
  have he := (idealBall_count K).eventually
    (Ioo_mem_nhds (show r/2 < r by linarith) (show r < r+1 by linarith))
  obtain ⟨m,hm⟩ := eventually_atTop.1 he
  let B := ((idealBall K m).card:ℝ)
  have hb : 0 ≤ B := Nat.cast_nonneg _
  refine ⟨min (r/2) ((m:ℝ)+1)⁻¹, r+1+B, by positivity, by positivity, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst n
    have hz : idealBall K 0 = ∅ := by
      ext I
      simp only [(idealBall_ball K _).mem,notMem_empty,iff_false]
      omega
    simp [hz]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn'
  rcases le_total m n with hl|hl
  · have hh : r/2 < ((idealBall K n).card:ℝ) / n ∧
        ((idealBall K n).card:ℝ) / n < r+1 := hm n hl
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hn₀.le).trans
      ((lt_div_iff₀ hn₀).mp hh.1).le, ((div_lt_iff₀ hn₀).mp hh.2).le.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hn₀.le)⟩
  · have h₁ : (1:Ideal (𝓞 K)) ∈ idealBall K n :=
      (idealBall_ball K n).mem 1 |>.mpr (by simp; omega)
    have h₂ : (1:ℝ) ≤ (idealBall K n).card := by
      exact_mod_cast card_pos.mpr ⟨_,h₁⟩
    have h₃ : idealBall K n ⊆ idealBall K m := fun a ha ↦ (idealBall_ball K m).mem a
      |>.mpr ⟨(((idealBall_ball K n).mem a).mp ha).1,
        le_trans (((idealBall_ball K n).mem a).mp ha).2 hl⟩
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn₀.le)
        (le_trans ?_ h₂)
      rw [inv_mul_le_iff₀ (by positivity),mul_one]
      exact le_trans (Nat.cast_le.mpr hl) (le_add_of_nonneg_right zero_le_one)
    · refine le_trans (show ((idealBall K n).card:ℝ) ≤ B from
        Nat.cast_le.mpr (card_le_card h₃)) ?_
      nlinarith

end
end
end PolynomialVisits.IdealSums
