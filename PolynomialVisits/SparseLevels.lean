module

public import PolynomialVisits.ChowlaCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A signed central-level criterion on any divergent harmonic subseries -/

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

def Harmonic (J : Set ℕ) := ¬Summable (fun j : ℕ ↦ if j ∈ J then 1/(j:ℝ) else 0)

theorem all_levels : Harmonic Set.univ := by
  simpa only [Harmonic,Set.mem_univ,ite_true] using Real.not_summable_one_div_natCast

theorem finite_levels (h : Harmonic J) (n : ℕ) (C : ℝ) :
    ∃ T : Finset ℕ, (∀ j ∈ T, j ∈ J ∧ 0 < j ∧ n ≤ j) ∧
      C < ∑ j ∈ T, 1/(j:ℝ) := by
  let P := fun j : ℕ ↦ j ∈ J ∧ 0 < j ∧ n ≤ j
  let f := fun j ↦ if P j then 1/(j:ℝ) else 0
  by_contra! hT
  have hs : Summable f := by
    apply summable_of_sum_le (c := C)
    · intro j
      dsimp [f]
      split <;> positivity
    intro V
    have hh := hT (V.filter P) (fun j hj ↦ (mem_filter.mp hj).2)
    simpa only [sum_filter] using hh
  refine h (hs.congr_atTop ?_)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with j hj hj'
  simp [f,P,hj,show 0 < j from hj']

def centralScale (P : ℤ[X]) := 1 / √(2*π*factorCount P)

theorem scale_pos (hP : Regular P) : 0 < centralScale P := by
  have := hP.positive
  unfold centralScale
  positivity

theorem central_gaussian (P : ℤ[X]) (j : ℕ) :
    gaussian (factorCount P) j (factorCount P*j) = centralScale P := by
  simp [gaussian,centralScale]

def centralMass (P : ℤ[X]) (x : ℝ) (j : ℕ) (F : ℕ → ℂ) :=
  √(j:ℝ) * ‖density (dyad x) (largeCount P x) F j (factorCount P*j)‖

theorem central_test (hP : Regular P) (hJ : Harmonic J)
    (hV : ∀ᶠ x in atTop, ∀ n ∈ dyad x, ‖V x n‖ ≤ 1)
    (hv : ∀ e : ℝ, 0 < e → ∀ᶠ j : ℕ in atTop, j ∈ J →
      ∀ᶠ x : ℝ in atTop, centralMass P x j (V x) ≤ e) :
    Tendsto (fun x ↦ complexMean (dyad x) (V x)) atTop (𝓝 0) := by
  obtain ⟨Q,R,hc⟩ := dyadic_controls hP
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  have hp := scale_pos hP
  let e := centralScale P*δ/2
  have he : 0 < e := by unfold e;positivity
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hv e he)
  obtain ⟨T,ht,ht'⟩ := finite_levels hJ n (R/e^2)
  have hy : ∀ᶠ x : ℝ in atTop, ∀ j ∈ T, centralMass P x j (V x) ≤ e :=
    (eventually_all_finset T).mpr (fun j hj ↦ hn j (ht j hj).2.2 (ht j hj).1)
  filter_upwards [hc,hy,hV,fixed_indices T (fun j hj ↦ (ht j hj).2.1)] with x hw hx h hs
  rw [dist_zero_right]
  obtain ⟨D,hD,hr⟩ := (hw (V x) h).2
  by_contra! hδ'
  have hb (j) (hj : j ∈ T) : e^2 ≤ D j := by
    refine le_trans (pow_le_pow_left₀ he.le ?_ 2) (hD j (hs hj) (factorCount P*j))
    rw [localError,central_gaussian,norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le ..)
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    have hi := hx j hj
    unfold centralMass at hi
    have hu := mul_le_mul_of_nonneg_left hδ' hp.le
    unfold e at *
    linarith
  refine (not_le_of_gt ((div_lt_iff₀ (by positivity : 0 < e^2)).mp ht')) ?_
  rw [sum_mul]
  refine le_trans ?_ (le_trans (sum_le_sum_of_subset_of_nonneg hs ?_) hr)
  · refine sum_le_sum fun j hj ↦ ?_
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (hb j hj) (Nat.cast_nonneg _)
  exact fun j hj _ ↦ div_nonneg ((sq_nonneg _).trans (hD j hj 0)) (Nat.cast_nonneg _)

end Signs

end
end
end PolynomialVisits
