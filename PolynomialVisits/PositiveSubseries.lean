module

public import PolynomialVisits.AveragedSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A one-sided test for a general polynomial and weight -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

variable {J : Set ℕ} {η δ : ℝ} {V : ℝ → ℕ → ℂ}

def PositiveLevels (P : ℤ[X]) (V : ℝ → ℕ → ℂ) (J : Set ℕ) :=
  limsup (fun j : ℕ ↦ limsup
    (fun x : ℝ ↦ ((levels P x (V x) j - densityMean x (V x):ℝ):EReal)) atTop)
    (atTop ⊓ 𝓟 J) ≤ 0

theorem Alternating.exceptions {r : ℕ → ℝ} {a B C : ℝ} (h : Alternating r a B C n)
    (hδ : 0 < δ) :
    ∑ j ∈ (Icc 1 n).filter (fun j ↦ δ ≤ (-1:ℝ)^j * B ∧ r j ≤ a+δ/2), 1/(j:ℝ) ≤
      4*C/δ^2 := by
  let T := (Icc 1 n).filter (fun j ↦ δ ≤ (-1:ℝ)^j * B ∧ r j ≤ a+δ/2)
  have he : ∑ j ∈ T, (δ/2)^2/(j:ℝ) ≤ C := by
    refine le_trans ?_ (le_trans (sum_le_sum_of_subset_of_nonneg (show T ⊆ Icc 1 n from filter_subset _ _)
      (fun j _ _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) h)
    refine sum_le_sum fun j hj ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    obtain ⟨hl,hu⟩ := (mem_filter.mp hj).2
    unfold predicted
    have hh : r j-(a+(-1:ℝ)^j*B) ≤ -δ/2 := by linarith
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have hh : (∑ j ∈ T, 1/(j:ℝ)) * δ^2 = 4*∑ j ∈ T, (δ/2)^2/(j:ℝ) := by
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  exact hh.trans_le (mul_le_mul_of_nonneg_left he (by norm_num))

theorem positive_levels (hP : Regular P) (hJ : BothParities J)
    (hV : ∀ᶠ x in atTop, ∀ n ∈ dyad x, ‖V x n‖ ≤ 1) (h : PositiveLevels P V J) :
    Tendsto (fun x ↦ densityMean x (full P (V x))) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := alternating hP
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  unfold PositiveLevels at h
  have hh := eventually_lt_of_limsup_lt (lt_of_le_of_lt h
    (show (0:EReal) < ((δ/2:ℝ):EReal) by exact_mod_cast half_pos hδ))
  rw [Filter.eventually_inf_principal] at hh
  obtain ⟨n,hn⟩ := eventually_atTop.1 hh
  have he (r : ℕ) (hr : r < 2) : ∀ᶠ x : ℝ in atTop,
      (-1:ℝ)^r * densityMean x (full P (V x)) < δ := by
    obtain ⟨T,ht,ht'⟩ := finite_parity hJ hr n (4*C/δ^2)
    have hy : ∀ᶠ x : ℝ in atTop, ∀ j ∈ T,
        levels P x (V x) j - densityMean x (V x) < δ/2 := by
      refine (eventually_all_finset T).mpr fun j hj ↦ ?_
      filter_upwards [eventually_lt_of_limsup_lt
        (hn j (ht j hj).2.2.2 (ht j hj).1)] with x hx
      exact EReal.coe_lt_coe_iff.mp hx
    filter_upwards [hy,hc,hV,fixed_indices T (fun j hj ↦ (ht j hj).2.2.1)] with x hx hw hv hs
    by_contra! hδ'
    have hh := (hw (V x) hv ⌊log (log x)⌋₊ (Finset.Subset.refl _)).exceptions hδ
    refine (not_le_of_gt ht') (le_trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ by positivity)) hh)
    intro j hj
    exact mem_filter.mpr ⟨hs hj,by rw [parity_power (ht j hj).2.1];exact hδ',
      by linarith [hx j hj]⟩
  filter_upwards [he 0 (by decide),he 1 (by decide)] with x hp hn
  rw [Real.dist_eq,sub_zero,abs_lt]
  simp only [pow_zero,pow_one,one_mul,neg_mul] at hp hn
  constructor <;> linarith

end Signs

end
end
end PolynomialVisits
