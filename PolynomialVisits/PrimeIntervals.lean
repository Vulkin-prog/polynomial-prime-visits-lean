module

public import PolynomialVisits.SameShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary reciprocal-prime estimate for arbitrary multiplicative intervals -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]

theorem reciprocal_split {H h : ℝ} (hH : 0 < H)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, h < log p ∧ log p ≤ H)
    (n : ℕ) (hn : H ≤ h * 2^n) :
    ∑ p ∈ T, (p:ℝ)⁻¹ ≤ 4 * (n:ℝ) := by
  induction n generalizing T H with
  | zero =>
    simp only [pow_zero,mul_one] at hn
    have he : T = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦
      ((hb p hp).1.trans_le ((hb p hp).2.trans hn)).false
    simp [he]
  | succ n ih =>
    let U := T.filter (fun p : ℕ ↦ log p ≤ H/2)
    let V := T.filter (fun p : ℕ ↦ ¬log p ≤ H/2)
    have h₁ := ih (T := U) (H := H/2) (by positivity)
      (fun p h ↦ hp p (mem_filter.mp h).1)
      (fun p h ↦ ⟨(hb p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      (by rw [pow_succ] at hn; linarith)
    have h₂ : Band V H 0 := by
      intro p h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      simpa only [pow_zero,div_one] using And.intro (lt_of_not_ge h') (hb p h).2
    have h₃ := h₂.density (x := fun p ↦ (p:ℝ)⁻¹) hH
      (fun p h ↦ hp p (mem_filter.mp h).1) zero_le_one (by simp)
    rw [←sum_filter_add_sum_filter_not T (fun p : ℕ ↦ log p ≤ H/2)]
    push_cast
    linarith

theorem reciprocal_interval {H h z : ℝ} (hh : 0 < h) (hH : 0 < H)
    (hz : 0 ≤ z) (hu : log H - log h ≤ z)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, h < log p ∧ log p ≤ H) :
    ∑ p ∈ T, (p:ℝ)⁻¹ ≤ 8*z + 4 := by
  let n := ⌈2*z⌉₊
  have hn : 2*z ≤ n := Nat.le_ceil _
  have hx : (n:ℝ) < 2*z+1 := Nat.ceil_lt_add_one (by positivity)
  have he : H ≤ h * 2^n := by
    rw [←log_le_log_iff hH (by positivity),log_mul hh.ne' (by positivity),log_pow]
    have h₂ := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)]
  linarith [reciprocal_split hH hp hb n he]

theorem reciprocal_full (hl : 0 < L) (hb : 1 ≤ B) (hm : 0 ≤ M) :
    ∑ p ∈ observed L M B, (p:ℝ)⁻¹ ≤ 8*(B+M) + 4 := by
  have hB := zero_lt_one.trans_le hb
  refine reciprocal_interval (h := L / exp M) (H := L*B) (by positivity) (by positivity)
    (by positivity) ?_ (fun _ hp ↦ (mem_observed.mp hp).1) ?_
  · rw [log_mul hl.ne' hB.ne',log_div hl.ne' (exp_pos _).ne',log_exp]
    linarith [log_le_sub_one_of_pos hB]
  intro p hp
  obtain ⟨ha,hc,hd⟩ := mem_observed.mp hp
  rw [←log_cut]
  exact ⟨log_lt_log (by unfold cutAt; positivity) hc,
    (log_le_iff_le_exp (Nat.cast_pos.mpr ha.pos)).mpr hd⟩

theorem reciprocal_upper (h : Regime C c L u₀) (hb : 1 ≤ B)
    (ht : ∀ p ∈ T, p.Prime ∧ exp (L/u₀) < p ∧ (p:ℝ) ≤ exp (L*B)) :
    ∑ p ∈ T, (p:ℝ)⁻¹ ≤ (8*B+12) * log (2+u₀) := by
  have hB := zero_lt_one.trans_le hb
  have hl := h.length
  have hu := h.pos
  have hw := h.weight
  refine le_trans (reciprocal_interval (h := L/u₀) (H := L*B) (z := B+log (2+u₀))
    (by positivity) (by positivity) (by linarith) ?_ (fun _ hp ↦ (ht _ hp).1) ?_) ?_
  · rw [log_mul hl.ne' hB.ne',log_div hl.ne' hu.ne']
    linarith [log_le_sub_one_of_pos hB,log_le_log hu (show u₀ ≤ 2+u₀ by linarith)]
  · intro p hp
    obtain ⟨ha,hc,hd⟩ := ht p hp
    have hr : (0:ℝ) < p := Nat.cast_pos.mpr ha.pos
    exact ⟨(lt_log_iff_exp_lt hr).mpr hc,(log_le_iff_le_exp hr).mpr hd⟩
  nlinarith

end
end
end PolynomialVisits.Valuations
