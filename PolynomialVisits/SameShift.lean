module

public import PolynomialVisits.CellDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single shift for all later times and all additive observables -/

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

def cutSum {ι : Type*} (L t : ℝ) (F : ℕ → (ι → ℕ) → D) (a : W → ι → ℕ) :=
  ∑ p : W, if cutAt (exp L) t < p.val then F p (a p) else 0

def gap {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ)
    (F : ℕ → (ι → ℕ) → D) (z : ℕ × (W → ι → ℕ)) :=
  cutSum L t F (listing P s W z.1) - cutSum L t F z.2

omit [Fintype ι] in
theorem agree_low (h : T ⊆ W) (z : ℕ × (W → ι → ℕ)) (he : ¬disagree P s h z)
    (p : W) (hp : p.val ∈ T) : listing P s W z.1 p = z.2 p := by
  have hh : listing P s T z.1 = project h z.2 := not_ne_iff.mp he
  exact congrFun hh ⟨p,hp⟩

theorem cut_below (hL : 0 < L) (hu : 0 < u₀) (h : u₀ ≤ exp t) :
    cutAt (exp L) t ≤ exp (L/u₀) := by
  rw [←log_le_iff_le_exp (show 0 < cutAt (exp L) t from by unfold cutAt; positivity),log_cut]
  exact div_le_div_of_nonneg_left hL.le hu h

omit [Fintype ι] in
theorem all_gaps (h : band L M u₀ ⊆ observed L M B)
    (z : ℕ × (observed L M B → ι → ℕ)) (he : ¬disagree P s h z)
    (hc : cutAt (exp L) t ≤ exp (L/u₀)) (hL : 0 < L)
    (hr : t ≤ r) (hr' : r ≤ M) (F : ℕ → (ι → ℕ) → D) :
    gap P s L r F z = gap P s L M F z := by
  unfold gap cutSum
  rw [←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have hi := one_lt_exp_iff.mpr hL
  by_cases hp : cutAt (exp L) r < (p.val:ℝ)
  · simp only [ite_eq_left hp,ite_eq_left ((cutAt_anti hi hr').trans_lt hp)]
  have hb : (p.val:ℝ) ≤ exp (L/u₀) :=
    (le_of_not_gt hp).trans ((cutAt_anti hi hr).trans hc)
  have hz := mem_observed.mp p.2
  have ha := agree_low h z he p (mem_band.mpr ⟨hz.1,hz.2.1,hb⟩)
  simp only [ha,sub_self]

theorem time_square (ht : 32 ≤ t) : t^2 ≤ exp t := by
  refine le_trans ?_ (large_time ht)
  nlinarith [sq_nonneg (t^2-1),show 1 ≤ t^2 by nlinarith]

theorem Prescription.band_mismatch (H : Prescription P s (frozen L M) v N C σ L K
    (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (h : band L M u₀ ⊆ observed L M B)
    (hu : sieveThreshold C (σ/2000) ≤ u₀) (hl : u₀ ≤ sieveParam L M) :
    prob R.plan.law (disagree P s h) ≤ 45 * loss (σ/2000) u₀ :=
  (H.rescale hu hl).mismatch R h (band_initial L M B u₀)
    (fun _ hp ↦ (log_le_iff_le_exp (Nat.cast_pos.mpr (mem_band.mp hp).1.pos)).mpr
      (mem_band.mp hp).2.2) (band_disjoint _ _ _)

/-- The exceptional event in (sameshift) can be taken simultaneously over
all later thresholds and all additive functions, with values in any fixed
abelian group. The common coupling is independent of all these choices. -/
theorem Prescription.sameshift (H : Prescription P s (frozen L M) v N C σ L K
    (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hb : 1 ≤ B) (ht : 32 ≤ t) (hm : t ≤ M)
    (hu : sieveThreshold C (σ/2000) ≤ t^2) (hz : 3/2 ≤ cutAt (exp L) M) :
    prob R.plan.law (fun z ↦ ∃ r ∈ Set.Icc t M, ∃ F : ℕ → (ι → ℕ) → D,
      gap P s L r F z ≠ gap P s L M F z) ≤
      45 * exp (-(σ/2000 * t^2 * log (2+t))) := by
  have hl := H.regime.length
  have he := time_room hl (zero_lt_one.trans_le H.scale.log_length) (ht.trans hm) hz
  have ht' : 1 ≤ t^2 := by nlinarith
  have hv : t^2 ≤ sieveParam L M := le_trans (by nlinarith : t^2 ≤ 2*M^2) he
  have hs := band_subset (M := M) hl.le hb ht'
  refine (R.weight.mono ?_).trans ((H.band_mismatch R hs hu hv).trans ?_)
  · rintro z ⟨r,⟨hr,hr'⟩,F,hF⟩
    exact of_not_not fun h ↦ hF (all_gaps hs z h
      (cut_below hl (zero_lt_one.trans_le ht') (time_square ht)) hl hr hr' F)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
  exact mul_le_mul_of_nonneg_left (log_le_log (by linarith : 0 < 2+t) (by nlinarith))
    (mul_nonneg H.regime.rate.le (sq_nonneg _))

end
end
end PolynomialVisits.Valuations
