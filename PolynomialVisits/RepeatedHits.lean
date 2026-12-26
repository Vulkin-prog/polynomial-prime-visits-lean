module

public import PolynomialVisits.HitTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A summable local cost for repeated hits, with no restriction on the other coordinates -/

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
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}

theorem count_le (m : Bool) (a : ℕ) : count m a ≤ a := by
  unfold count;split
  · exact le_rfl
  · exact min_le_left ..

theorem count_pos (m : Bool) (a : ℕ) : 1 ≤ count m a ↔ 1 ≤ a := by
  unfold count;split <;> simp

def nextHits (r : ℝ) (n k : ℕ) := ∑ x ∈ range n, r^x * flag (x+2 ≤ k)

theorem local_power (r : ℝ) (hr : 1 ≤ r) (m : Bool) (a k n : ℕ) (ha : a ≤ k) (hk : k ≤ n) :
    r^(count m a) ≤ hitTest r (1 ≤ a) + (r-1)*r*nextHits r n k := by
  have hc := (count_le m a).trans ha
  have hs := power_indicator r _ (hc.trans (hk.trans (Nat.le_succ n)))
  rw [hs,sum_range_succ',pow_zero,one_mul,count_pos,add_comm
    (∑ x ∈ range n, _),mul_add,mul_assoc]
  unfold hitTest nextHits
  rw [←add_assoc]
  have h₀ := zero_le_one.trans hr
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [←mul_assoc,←pow_succ']
  exact mul_le_mul_of_nonneg_left (by
    by_cases h : x+2 ≤ count m a
    · simp [flag,h,h.trans hc]
    rw [flag,ite_eq_right h]
    exact (flag_bounds _).1) (by positivity)

theorem RootLimit.next_hits (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (V : Finset (ι → ℕ)) (n : ℕ) (hr : 0 ≤ r) (hu : r/p ≤ 3/4) :
    ∑ u ∈ V, exactMass P s p u * nextHits r n (high u) ≤ C/(p:ℝ)^2*4 := by
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hw : (∑ u ∈ V, exactMass P s p u * nextHits r n (high u)) =
      ∑ x ∈ range n, r^x * ∑ u ∈ V, exactMass P s p u * flag (x+2 ≤ high u) := by
    simp only [nextHits,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun u _ ↦ mul_left_comm ..
  rw [hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geom_four (by positivity) hu n)
    (div_nonneg H.pos (sq_nonneg _)))
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ (mul_le_mul_of_nonneg_left
    (H.upper_finite hp s V (show 0 < x+2 by omega)) (pow_nonneg hr x)).trans_eq ?_
  rw [div_pow,pow_add]
  field_simp

theorem power_negative (hr : 0 ≤ r) (ht : r ≤ 1) (m : Bool) (a : ℕ) :
    r^(count m a) ≤ hitTest r (1 ≤ a) := by
  rw [hitTest_value]
  split
  · rename_i h
    simpa using pow_le_pow_of_le_one hr ht ((count_pos m a).mpr h)
  exact pow_le_one₀ hr ht

theorem RootLimit.exact_hit (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (i : ι) (V : Finset (ι → ℕ)) (m : Bool) (ht : |θ| ≤ 1/4) :
    ∑ u ∈ V, exactMass P s p u * exp (θ * (count m (u i):ℝ)) ≤
      exp ((θ + θ^2)*(hitRate P p i:ℝ) + 16*C*|θ|/(p:ℝ)^2) := by
  have hh : |θ| ≤ 1 := by linarith
  have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hc := H.pos
  have hw : exp θ - 1 ≤ θ + θ^2 := by
    linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le hh)).2]
  have hi := (finite_test hp (exp_pos θ).le P s i V).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw (NNReal.coe_nonneg _)))
  refine le_trans ?_ (add_one_le_exp _)
  simp_rw [mul_comm θ (Nat.cast _ : ℝ),exp_natCast_mul]
  rcases le_total θ 0 with h|h
  · have hh' := sum_le_sum (s := V) fun u _ ↦ mul_le_mul_of_nonneg_left
      (power_negative (exp_pos θ).le (exp_le_one_iff.mpr h) m (u i)) (exact_nonneg hp P s u)
    linarith [hh'.trans hi,show 0 ≤ 16*C*|θ|/(p:ℝ)^2 by positivity]
  have hr := one_le_exp_iff.mpr h
  have he : exp θ ≤ 3/2 := by linarith [(abs_le.mp (abs_exp_sub_one_le hh)).2]
  have hu : exp θ/p ≤ 3/4 := (div_le_iff₀ hp₀).mpr (by
    linarith [show (2:ℝ) ≤ p by exact_mod_cast hp.two_le])
  have hd : 0 ≤ (exp θ-1)*exp θ := mul_nonneg (by linarith) (exp_pos _).le
  let n := V.sup high
  have hg := sum_le_sum (s := V) fun u hv ↦ mul_le_mul_of_nonneg_left
    (local_power _ hr m (u i) (high u) n (le_high _ _) (le_sup hv)) (exact_nonneg hp P s u)
  have he' : (exp θ-1)*exp θ ≤ 4*|θ| := by
    nlinarith [(abs_le.mp (abs_exp_sub_one_le hh)).2,abs_nonneg θ]
  have h₁ := mul_le_mul_of_nonneg_left (H.next_hits hp s V n (exp_pos _).le hu) hd
  have h₂ := mul_le_mul_of_nonneg_right he' (show 0 ≤ C/(p:ℝ)^2*4 by positivity)
  have h₃ : 4*|θ| * (C/(p:ℝ)^2*4) = 16*C*|θ|/(p:ℝ)^2 := by ring
  simp only [mul_add,mul_left_comm (exactMass _ _ _ _) ((exp θ-1)*exp θ),
    sum_add_distrib,←mul_sum] at hg
  exact hg.trans ((add_le_add hi (h₁.trans (h₂.trans_eq h₃))).trans_eq (by ring))

end
end
end PolynomialVisits.Valuations
