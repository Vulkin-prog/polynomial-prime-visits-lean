module

public import PolynomialVisits.ShortEnd
public import PolynomialVisits.LogMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the terminal times directly at the logarithmic scale -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory Valuations
open scoped Topology
variable {d j T q : ℕ} {S : Finset ℕ} {L M R c : ℝ}

theorem span_le_mass (hd : d = 1 ∨ d = 2) (T : ℕ) : logSpan T ≤ visitMass d T := by
  induction T with
  | zero => simp [logSpan,visitMass]
  | succ T ih =>
    have h : (1:ℝ) ≤ (↑(T+1:ℕ):ℝ) := by simp
    have hs : atomScale d (T+1) ≤ T+1 := by
      rcases hd with rfl|rfl
      · rw [atomScale,pow_one,Nat.cast_succ]
        exact sqrt_le_left (by positivity) |>.mpr (by push_cast at h; nlinarith)
      · rw [atomScale,sq_sqrt (Nat.cast_nonneg _),Nat.cast_succ]
    have hp : logSpan (T+1) - logSpan T ≤ 1 / (T+1:ℝ) := by
      rw [logSpan,logSpan,Nat.cast_succ,← log_div (by positivity) (by positivity)]
      exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
    rw [visitMass,sum_range_succ]
    exact sub_le_iff_le_add'.mp (le_trans (sub_le_sub_left ih _) (hp.trans
      (one_div_le_one_div_of_le (scale_pos_time (Nat.succ_pos _)) hs)))

def terminal (L : ℝ) (T : ℕ) := (Icc 1 T).filter (fun j : ℕ ↦ cutAt (exp L) j < L^2)

theorem terminal_room (hL : 0 < L) (hl : 1 ≤ log L) (hz : 3/2 ≤ cutAt (exp L) M)
    (hj : 1 ≤ (j:ℝ)) (h : cutAt (exp L) j ≤ L^2) :
    M ≤ (j:ℝ) + 8 + log j := by
  have hp := zero_lt_one.trans_le hl
  have h₁ := log_le_log (by unfold cutAt; positivity) h
  rw [log_cut,log_pow,Nat.cast_ofNat,div_le_iff₀ (exp_pos _)] at h₁
  have h₂ := log_le_log hL h₁
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by norm_num) hp.ne',log_exp] at h₂
  have h₃ : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₄ : log L ≤ 6*j := by linarith [half_log hp]
  have h₅ := log_le_log hp h₄
  rw [log_mul (by norm_num) (by linarith)] at h₅
  have h₇ := log_le_log (by positivity : 0 < 1/3*exp M) (cut_lower hz)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,one_div,log_inv] at h₇
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

theorem terminal_card (hL : 0 < L) (hl : 1 ≤ log L) (hz : 3/2 ≤ cutAt (exp L) M)
    (ht : (T:ℝ) ≤ M) :
    ((terminal L T).card:ℝ) ≤ 9 + logSpan T := by
  have hh : 0 ≤ logSpan T := Real.log_nonneg (by simp)
  by_cases hn : (terminal L T).Nonempty
  · let i := (terminal L T).min' hn
    obtain ⟨hb,hc⟩ := mem_filter.mp (show i ∈ terminal L T from min'_mem _ _)
    obtain ⟨hi,hj⟩ := mem_Icc.mp hb
    have hs : terminal L T ⊆ Icc i T :=
      fun j hj ↦ mem_Icc.mpr ⟨min'_le _ _ hj,(mem_Icc.mp (mem_filter.mp hj).1).2⟩
    have hx : ((terminal L T).card:ℝ) ≤ (↑(Icc i T).card:ℝ) := Nat.cast_le.mpr (card_le_card hs)
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hx
    have hu := terminal_room hL hl hz (show 1 ≤ (i:ℝ) by exact_mod_cast hi) hc.le
    have hv : log i ≤ logSpan T := log_le_log (by positivity)
      (by exact (Nat.cast_le.mpr hj).trans (by linarith))
    linarith
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  linarith

theorem terminal_bound (hL : 0 < L) (hl : 1 ≤ log L) (hz : 3/2 ≤ cutAt (exp L) M)
    (ht : (T:ℝ) ≤ M) (hp : 0 < T) (hd : d = 1 ∨ d = 2) :
    ((terminal L T).card:ℝ) / visitMass d T ≤ 10 := by
  rw [div_le_iff₀ (visitMass_pos d hp)]
  linarith [terminal_card hL hl hz ht,visitMass_one d hp,span_le_mass hd T]

end Occupation

end
end
end PolynomialVisits
