module

public import PolynomialVisits.PoissonFailures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both estimates for prime divisors of the product of resultants -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {R : Matched P s E W} {G : WithCounts R}

theorem late_cutoff (hl : 1 ≤ log L) (hl' : 0 < L)
    (ht : cutAt (exp L) t < L^2) : log L ≤ 2*(t+1) := by
  have hw : 0 < log L := zero_lt_one.trans_le hl
  have h₀ := log_lt_log (by unfold cutAt; positivity) ht
  rw [log_cut,log_pow] at h₀
  push_cast at h₀
  have he := log_lt_log (div_pos hl' (exp_pos _)) h₀
  rw [log_div hl'.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num) hw.ne'] at he
  linarith [half_log hw,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem short_reciprocals (hl : 1 ≤ log L) (hl' : 0 < L) (ht : 0 ≤ t)
    (hz : 3/2 ≤ cutAt (exp L) t)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, cutAt (exp L) t < p ∧ (p:ℝ) ≤ L^2) :
    ∑ p ∈ T, (p:ℝ)⁻¹ ≤ 200 * log (2+t) := by
  have hw : 0 < log L := zero_lt_one.trans_le hl
  have hh : 1/2 ≤ log (2+t) := by
    have hg := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at hg
    exact hg.trans (log_le_log (by norm_num) (by linarith))
  rcases T.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; linarith
  obtain ⟨p,hp'⟩ := h
  have hc := late_cutoff hl hl' ((hb _ hp').1.trans_le (hb _ hp').2)
  have he : log (2*log L) - log (1/3) ≤ 24 * log (2+t) := by
    rw [←log_div (by positivity) (by norm_num)]
    have hi := log_le_log (show 0 < (2*log L)/(1/3) by positivity)
      (by linarith : 2*log L/(1/3) ≤ 12*(2+t))
    rw [log_mul (by norm_num) (by positivity)] at hi
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 12 by norm_num)]
  refine le_trans (reciprocal_interval (by norm_num) (by positivity)
    (by linarith) he hp ?_) (by linarith)
  intro q hq
  have ha := log_lt_log (by unfold cutAt; positivity) (hb q hq).1
  have hh := one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/2 by norm_num)
  norm_num at hh
  have hg := log_le_log (Nat.cast_pos.mpr (hp q hq).pos) (hb q hq).2
  rw [log_pow] at hg
  push_cast at hg
  exact ⟨(hh.trans (log_le_log (by norm_num) hz)).trans_lt ha,hg⟩

theorem bad_above_square (hd : d ≠ 0) (hl : 0 < L) (he : log d ≤ B*L)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, L^2 ≤ p) :
    ∑ p ∈ T with p ∣ d, (p:ℝ)⁻¹ ≤ 2*B/L := by
  refine (bad_primes hd hp (by positivity) hb).trans ?_
  rw [div_le_div_iff₀ (by positivity) hl]
  linarith [mul_le_mul_of_nonneg_right he hl.le]

theorem bad_above_cutoff (hd : d ≠ 0) (hl : 1 ≤ log L) (hl' : 0 < L)
    (he : log d ≤ B*L) (ht : 0 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, cutAt (exp L) t < p) :
    ∑ p ∈ T with p ∣ d, (p:ℝ)⁻¹ ≤ 200 * log (2+t) + 2*B/L := by
  let S := T.filter (· ∣ d)
  rw [←sum_filter_add_sum_filter_not S (fun p ↦ (p:ℝ) ≤ L^2)]
  refine add_le_add (short_reciprocals hl hl' ht hz
    (fun p h ↦ hp p (mem_filter.mp (mem_filter.mp h).1).1)
    (fun p h ↦ ⟨hb p (mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)) ?_
  have hq : S.filter (fun p : ℕ ↦ ¬(p:ℝ) ≤ L^2) =
      (T.filter (fun p : ℕ ↦ ¬(p:ℝ) ≤ L^2)).filter (· ∣ d) := by
    ext p
    simp [S,and_assoc,and_comm]
  rw [hq]
  exact bad_above_square hd hl' he (fun p h ↦ hp p (mem_filter.mp h).1)
    (fun p h ↦ (lt_of_not_ge (mem_filter.mp h).2).le)

end
end
end PolynomialVisits.Valuations
