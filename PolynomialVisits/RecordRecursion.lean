module

public import PolynomialVisits.TerminalOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A last-letter recurrence for the record integrals, including the empty word -/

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
variable [Fintype ι]

def ending (c : ι → ℝ) (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | q+1, t => ∑ b : Fin (q+1) → ι, ∫ x in cube (q+1) t, lastWeight c D h L b x

@[simp] theorem ending_one (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (q : ℕ) (t : ℝ) :
    ending c D h (fun _ _ ↦ 1) (q+1) t = coeffAt c D h (q+1) t := by
  simp [ending,lastWeight,coeffAt,piece]

theorem fresh_sum (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ)
    (hh : Probe h H) (hl : Terminal L B)
    (q : ℕ) (ht : t ≤ 1) :
    (∑ a, ∑ b : Fin q → ι, ∫ x in cube (q+1) t, fresh c D h L (append b a) x) =
    ∫ u in Set.Ioo 0 t, coeffAt c D h q u * opening c h L u := by
  have he (a : ι) : IntegrableOn (fun u ↦ coeffAt c D h q u * bonus c h L a u)
      (Set.Ioo 0 t) := by
    simp only [coeffAt,sum_mul]
    exact integrable_finsetSum _ fun b _ ↦ fresh_term hc D hh hl b a ht
  simp only [fresh_integral hc D hh hl _ _ ht,opening,mul_sum]
  rw [integral_finsetSum _ (fun a _ ↦ he a)]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [coeffAt,sum_mul]
  rw [integral_finsetSum _ (fun b _ ↦ fresh_term hc D hh hl b a ht)]

theorem short_sum (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hd : ∀ a b, 0 ≤ D a b ∧ D a b ≤ 1)
    (hh : Probe h H) (hl : Terminal L B)
    (q : ℕ) (ht : t ≤ 1) :
    (∑ a, ∑ b : Fin q → ι, ∫ x in cube (q+1) t, shortPart c D h L (append b a) x) =
    ending c D h (advance D h L) q t := by
  cases q with
  | zero => simp [short_first,ending]
  | succ q =>
    rw [sum_comm,ending]
    refine sum_congr rfl fun b _ ↦ ?_
    have he : lastWeight c D h (advance D h L) b =
        fun x ↦ ∑ a, lastWeight c D h (follow D h L a) b x := by
      funext x
      simp only [lastWeight,advance,mul_sum]
    rw [he,integral_finsetSum _ (fun a _ ↦
      last_integrable hc D hh (follow_terminal hd hh hl a) b ht)]
    exact sum_congr rfl fun a _ ↦ short_integral hc hd hh hl b a ht

/-- Either the last letter starts a new block or the last gap has
an admissible length determined by the previous letter. -/
theorem ending_step (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hd : ∀ a b, 0 ≤ D a b ∧ D a b ≤ 1)
    (hh : Probe h H) (hl : Terminal L B)
    (q : ℕ) (ht : t ≤ 1) :
    ending c D h L (q+1) t =
      (∫ u in Set.Ioo 0 t, coeffAt c D h q u * opening c h L u) +
        ending c D h (advance D h L) q t := by
  rw [ending,append_sum,← fresh_sum hc D hh hl q ht,← short_sum hc hd hh hl q ht,
    ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun b _ ↦ last_split hc D hh hl _ ht

theorem ending_bound (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ)
    (hh : Probe h H) (hl : Terminal L B)
    (q : ℕ) (ht : t ≤ 1) : ‖ending c D h L q t‖ ≤ (Fintype.card ι * H)^q * B := by
  cases q with
  | zero => simpa [ending] using hl.size
  | succ q =>
    have he (b : Fin (q+1) → ι) :
        ‖∫ x in cube (q+1) t, lastWeight c D h L b x‖ ≤ H^(q+1) * B := by
      have hh' : volume.real (cube (q+1) t) ≤ 1 := by
        have hle := measureReal_mono (μ := volume) (cube_sub (q := q+1) ht)
          (interior_lt_top _).ne
        simpa [interiorVolume,content] using hle
      refine (norm_setIntegral_le_of_norm_le_const (cube_finite _ _)
        (C := H^(q+1) * B) ?_).trans (mul_le_of_le_one_right
          (mul_nonneg (pow_nonneg hh.size _) hl.size) hh')
      intro x hx
      rw [lastWeight,norm_mul]
      exact mul_le_mul (weight_bound hc D hh b (cube_sub ht hx))
        (hl.range _ _ (summit_inside (cube_sub ht hx) _))
        (norm_nonneg _) (pow_nonneg hh.size _)
    rw [ending]
    refine (norm_sum_le ..).trans ?_
    simpa [Fintype.card_fun,mul_pow,mul_assoc] using sum_le_card_nsmul
      (univ : Finset (Fin (q+1) → ι)) _ (H^(q+1)*B) (fun b _ ↦ he b)

end Occupation

end
end
end PolynomialVisits
