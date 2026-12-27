module

public import PolynomialVisits.CountTransfer
public import PolynomialVisits.ShiftMoment
public import PolynomialVisits.ShiftTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform moment costs for a target chosen by a dependent shift -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ι → ℤ}
    {X : (ι → ℤ) → Ω → ℝ} {M C K : ℝ} {T q d : ℕ}

/-- A deterministic finite majorant. A shift outside the finite set is already
paid for by its exponential moment. -/
theorem choice_le (x : (ι → ℤ) → ℝ) (hb : ∀ w, x w ≤ M) (u : ι → ℤ) :
    x u ≤ (32:ℝ)^length₁ u + ∑ w ∈ short ι M, (1/2:ℝ)^length₁ w * x w ^ 2 := by
  have hp := short_shift_cost (length₁ u)
  have hc : 0 ≤ ∑ w ∈ short ι M, (1/2:ℝ)^length₁ w * x w ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  by_cases hu : u ∈ short ι M
  · have hh := single_le_sum (s := short ι M) (f := fun w ↦ (1/2:ℝ)^length₁ w * x w ^ 2)
      (fun _ _ ↦ by positivity) hu
    rcases le_total (x u) ((2:ℝ)^length₁ u) with h|h
    · exact (h.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)).trans
        (le_add_of_nonneg_right hc)
    have hx : 0 ≤ x u := le_trans (by positivity) h
    refine le_trans ?_ (hh.trans (le_add_of_nonneg_left (by positivity)))
    rw [one_div,inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity),sq]
    exact mul_le_mul_of_nonneg_left h hx
  · have hl := lt_of_not_ge (mt mem_short.mpr hu)
    exact (hb u).trans ((le_trans hl.le ((le_add_of_nonneg_left zero_le_one).trans hp)).trans
      (le_add_of_nonneg_right hc))

omit [IsProbabilityMeasure μ] in
theorem choice_integral (hU : ShiftMoment μ U C) (hK : 0 ≤ K)
    (hi : Integrable (fun z ↦ X (U z) z) μ) (hb : ∀ w z, X w z ≤ M)
    (hs : ∀ w, Integrable (fun z ↦ X w z ^ 2) μ)
    (hv : ∀ w, (∫ z, X w z^2 ∂μ) ≤ K) :
    (∫ z, X (U z) z ∂μ) ≤ C + geometricMass ^ Fintype.card ι * K := by
  let f (w : ι → ℤ) (z : Ω) := (1/2:ℝ)^length₁ w * X w z ^ 2
  have hf (w) (_ : w ∈ short ι M) : Integrable (f w) μ := (hs w).const_mul _
  have hh (z) := choice_le (fun w ↦ X w z) (fun w ↦ hb w z) (U z)
  refine (integral_mono hi (hU.1.add (integrable_finsetSum _ hf)) hh).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hU.1 (integrable_finsetSum _ hf),integral_finsetSum _ hf]
  refine add_le_add hU.2 (le_trans ?_ (mul_le_mul_of_nonneg_right
    (geometric_bound (short ι M)) hK))
  rw [sum_mul]
  refine sum_le_sum fun w _ ↦ ?_
  rw [show (∫ z, f w z ∂μ) = _ from integral_const_mul _ _]
  exact mul_le_mul_of_nonneg_left (hv w) (by positivity)

theorem count_le {E S : Type*} (Z : ℕ → S → E) (k : ℕ → E) (T : ℕ) (z : S) :
    countAt Z k 1 T z ≤ T := by
  simpa [countAt,Nat.card_Icc] using sum_le_card_nsmul (Icc 1 T)
    (fun j ↦ point Z k j z) 1 (fun j _ ↦ point_le ..)

theorem ratio_le {E S : Type*} (d : ℕ) (Z : ℕ → S → E) (k : ℕ → E)
    (ht : 0 < T) (z : S) : ratio d Z k T z ≤ T :=
  (div_le_self (countAt_nonneg _ _ (fun _ _ ↦ zero_le_one) _) (visitMass_one d ht)).trans
    (count_le ..)

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {Y : ℕ → Ω → E}

theorem Kernel.ratio_bound (P : Kernel μ T d Y K) (ht : 0 < T)
    (k : ℕ → E) (q : ℕ) :
    (∫ ω, ratio d Y k T ω^q ∂μ) ≤ momentCost K 1 q := by
  simp only [ratio,div_pow,integral_div]
  exact (div_le_iff₀ (pow_pos (visitMass_pos d ht) _)).mpr
    (P.moment ht k (w := 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) zero_le_one q)

def selectionCost (r : ℕ) (C K : ℝ) (q : ℕ) :=
  C + geometricMass ^ r * momentCost K 1 (q*2)

theorem Kernel.dependent_level (P : Kernel μ T d Y K) (ht : 0 < T)
    (hu : Measurable U) (hU : ShiftMoment μ U C) (k : (ι → ℤ) → ℕ → E) (q : ℕ) :
    Integrable (fun z ↦ ratio d Y (k (U z)) T z ^ q) μ ∧
    (∫ z, ratio d Y (k (U z)) T z ^ q ∂μ) ≤ selectionCost (Fintype.card ι) C K q := by
  let f (w : ι → ℤ) (z : Ω) := ratio d Y (k w) T z ^ q
  have hb (w z) : f w z ≤ (T:ℝ)^q :=
    pow_le_pow_left₀ (ratio_nonneg ..) (ratio_le d Y _ ht z) _
  have hm : Measurable (fun z ↦ f (U z) z) := by
    have hh : Measurable (fun p : (ι → ℤ) × Ω ↦ f p.1 p.2) :=
      measurable_from_prod_countable_right fun w ↦
        (ratio_meas P.meas d (k w)).pow_const q
    exact hh.comp (hu.prodMk measurable_id)
  have hi : Integrable (fun z ↦ f (U z) z) μ :=
    Integrable.of_bound hm.aestronglyMeasurable ((T:ℝ)^q)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (show 0 ≤ f (U z) z from pow_nonneg (ratio_nonneg ..) _)]
        exact hb ..)
  refine ⟨hi,choice_integral (K := momentCost K 1 (q*2)) hU ?_ hi hb ?_ ?_⟩
  · have := P.pos
    unfold momentCost
    positivity
  · intro w
    simpa only [f,pow_mul] using ratio_integrable (μ := μ) P.meas d (k w) (q*2)
  · intro w
    simpa only [f,pow_mul] using P.ratio_bound ht (k w) (q*2)

end Occupation

end
end
end PolynomialVisits
