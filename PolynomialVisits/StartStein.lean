module

public import PolynomialVisits.SteinTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the differences at the finitely many initial times -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E P K : ℝ} {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}
  {Y : Type*} [AddCommGroup Y] {φ : (ι → ℤ) →+ Y} {W : ℕ → ℝ}
variable {u : ℕ → ι → ℝ≥0} {i : ι} {x : ι → ℤ}
  {a b : ℕ → (ι → ℤ) → ℂ}

theorem Variation.cost {X : Type*} {f : X → ℂ} {c w : ℝ} (hf : Variation f c)
    (hw : 0 ≤ w) : lawCost w f ≤ (1+w)*c^2 := by
  have hh (T : Finset X) : (∑ x ∈ T, ‖f x‖^2) ≤ c^2 :=
    (sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _) (hf T) 2)
  rw [lawCost,add_mul,one_mul]
  exact add_le_add (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hf.bound 2)
    (mul_le_mul_of_nonneg_left ((summable_norm_sq hf.summable).tsum_le_of_sum_le hh) hw)

omit [DecidableEq ι] in
theorem UnitTest.variation {X : Ω → ι → ℤ} (hF : UnitTest μ F) (hx : Measurable X) :
    Variation (weightedLaw μ F X) 1 := by
  refine (weightedLaw_variation hF.int hx).mono ?_
  simpa using integral_mono_ae hF.int.norm (integrable_const (1:ℝ)) hF.2

omit [DecidableEq ι] in
theorem qC_total (t : ι → ℝ≥0) : Variation (qC t) 1 := by
  intro T
  simp only [qC_norm]
  exact ((qMass_sum t).summable.sum_le_tsum _ (fun x _ ↦ qMass_nonneg _ x)).trans_eq
    (qMass_sum t).tsum_eq

theorem delta_variation (hF : UnitTest μ F) (hx : Measurable (Z j))
    (u : ℕ → ι → ℝ≥0) (i : ι) :
    Variation (delta i (deviation μ Z u F j)) 4 := by
  have h : Variation (deviation μ Z u F j) 2 :=
    ((hF.variation hx).sub ((qC_total (u j)).scale (∫ ω, F ω ∂μ))).mono
      (by linarith [hF.mean])
  exact ((h.comp (u := fun x ↦ x - stepAt i)
    (fun _ _ h ↦ sub_left_inj.mp h)).sub h).mono (by norm_num)

variable {m : ι → ℝ≥0} {s : ℝ} {X : Ω → ι → ℤ}

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem full_mean (hp : Matched (lawGrid μ X) m) (hx : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i) (i : ι) :
    HasSum (fun x ↦ μ.real {ω | X ω = x} * |(x i:ℝ)|) (m i:ℝ) := by
  apply (asInt_injective.hasSum_iff (fun x he ↦ by rw [negative_atom hx x he,zero_mul])).mp
  refine (hp.moment i).congr_fun fun z ↦ ?_
  simp only [Function.comp_apply,asInt,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (z i) : 0 ≤ (z i:ℝ)),lawGrid]

omit [DecidableEq ι] in
theorem weighted_coordinate (hp : Matched (lawGrid μ X) m) (hx : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i)
    (hm : Measurable X) (hF : UnitTest μ F) (hs : 0 < s) (i : ι) :
    Variation (fun x ↦ coordinate i s x * weightedLaw μ F X x) ((m i:ℝ) / s) := by
  intro T
  have h := full_mean hp hx i
  have hh := (h.summable.sum_le_tsum T (fun x _ ↦
    mul_nonneg measureReal_nonneg (abs_nonneg _))).trans_eq h.tsum_eq
  refine le_trans ?_ (div_le_div_of_nonneg_right hh hs.le)
  rw [sum_div]
  refine sum_le_sum fun x _ ↦ ?_
  rw [norm_mul,coordinate,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hs,
    mul_div_assoc,mul_comm (μ.real _)]
  exact mul_le_mul_of_nonneg_left (hF.cell_bound hm x) (by positivity)

theorem stein_variation (hp : Matched (lawGrid μ X) m) (hx : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i)
    (hm : Measurable X) (hF : UnitTest μ F) (hs : 0 < s) (i : ι) :
    Variation (stein i s (weightedLaw μ F X)) ((m i:ℝ)/s+1) := by
  rw [stein_difference]
  exact ((weighted_coordinate hp hx hm hF hs i).comp (u := fun x ↦ x - -stepAt i)
    (fun _ _ h ↦ sub_left_inj.mp h)).sub (hF.variation hm)

end
end
end PolynomialVisits
