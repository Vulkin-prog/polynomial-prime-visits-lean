module

public import PolynomialVisits.GaussianWalk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every central moment of the model on varying probability spaces -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter Matrix
open scoped NNReal Topology
variable {α κ : Type*} [Fintype κ] [DecidableEq κ] {l : Filter α} {n i j : α → ℕ}
    {Ω : α → Type*} [∀ z, MeasurableSpace (Ω z)]
    {μ : ∀ z, Measure (Ω z)}
    {Y : ∀ z, ℕ → Ω z → κ → ℤ}
    {K R C : ℝ} {m : κ → ℝ} {V : Matrix κ κ ℝ} {k : α → ℕ → κ → ℤ}

variable (H : ∀ᶠ z in l, GaussianWalk (μ z) (n z) (Y z) m V K C)
    (hk : ∀ᶠ z in l, Central m R (k z) (n z))

include H hk in
theorem central_transition (hi : ∀ᶠ z in l, i z < j z ∧ j z ≤ n z)
    (hg : Tendsto (fun z ↦ j z - i z) l atTop) :
    Tendsto (fun z ↦ atomScale (Fintype.card κ) (j z-i z) *
      factorAt (μ z) (Y z) (k z) 1 (i z) (j z)) l (𝓝 (center V)) := by
  let x z := k z (j z) - startAt (k z) (i z)
  have he : Tendsto (fun z ↦ scaled m (j z-i z) (x z)) l (𝓝 0) := by
    refine scaled_small (R := 2*R) hg ?_
    filter_upwards [hk,hi] with z hz ht
    exact hz.increment ht.1 ht.2
  refine gaussian_transition (C := C) hg ?_
    (((gaussValue_continuous V).tendsto _).comp he)
  filter_upwards [H,hi] with z hz ht
  simp only [factorAt,Pi.one_apply,one_mul]
  exact hz.local_limit ht.1 ht.2 (x z)

variable [l.IsCountablyGenerated]

include H hk in
theorem central_diagram (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hn : Tendsto n l atTop) (q : ℕ) :
    Tendsto (fun z ↦ diagram (μ z) (Y z) (k z) 1 q (n z) /
        duration (Fintype.card κ) (n z)^q)
      l (𝓝 (content (Fintype.card κ) q * center V ^ q)) := by
  refine chain_limit (f := fun z ↦ factorAt (μ z) (Y z) (k z) 1) hd hn
    (abs_nonneg K) ?_ (fun _ _ hi hg ↦ central_transition H hk hi hg) q
  filter_upwards [H] with z hz
  intro i j hi hj
  simp only [factorAt,Pi.one_apply,one_mul]
  rw [stepChance,abs_of_nonneg (mul_nonneg (atomScale_nonneg ..) (hit_nonneg ..))]
  exact (hz.peak hi hj _).trans (le_abs_self K)

def mainMoment (d : ℕ) (A : ℝ) (q : ℕ) := (q.factorial:ℝ) * (content d q * A^q)

include H hk in
theorem central_moment [∀ z, IsProbabilityMeasure (μ z)] (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hn : Tendsto n l atTop) (q : ℕ) :
    Tendsto (fun z ↦ (∫ ω, countAt (Y z) (k z) 1 (n z) ω ^ q ∂μ z) /
        duration (Fintype.card κ) (n z)^q)
      l (𝓝 (mainMoment (Fintype.card κ) (center V) q)) := by
  cases q with
  | zero =>
    simp [mainMoment]
    exact tendsto_const_nhds
  | succ q =>
    let d := Fintype.card κ
    let B := (q:ℝ) * (q+1) / 2 * 1
    let g z := duration d (n z)
    let e z := (∫ ω, countAt (Y z) (k z) 1 (n z) ω ^ (q+1) ∂μ z) -
      ((q+1).factorial:ℝ) * diagram (μ z) (Y z) (k z) 1 (q+1) (n z)
    have hu : Tendsto (fun z ↦ B * momentCost K 1 q * (visitMass d (n z) / g z)^q / g z)
        l (𝓝 0) :=
      (((((mass_asymptotic hd).comp hn).pow q).const_mul
        (B * momentCost K 1 q))).div_atTop ((duration_top d).comp hn)
    have he : Tendsto (fun z ↦ e z / g z^(q+1)) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hu
      filter_upwards [H,hn.eventually (eventually_gt_atTop 0)] with z hz ht
      have ha := factorial_error hz.meas hz.walk (k z) (w := 1)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) zero_le_one q
      have hm := hz.toKernel.moment ht (k z) (w := 1)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) zero_le_one q
      have hp : 0 < g z := duration_pos _ ht
      rw [Real.norm_of_nonneg (div_nonneg ha.1 (by positivity)),div_pow,
        ← mul_div_assoc,div_div, pow_succ]
      exact div_le_div_of_nonneg_right
        (ha.2.trans ((mul_le_mul_of_nonneg_left hm (show 0 ≤ B by dsimp [B]; positivity)).trans_eq
          (mul_assoc ..).symm)) (by positivity)
    have hf := ((central_diagram H hk hd hn (q+1)).const_mul ((q+1).factorial:ℝ)).add he
    rw [add_zero] at hf
    apply hf.congr
    intro z
    dsimp only [e,g,d]
    ring

def returnMoment (d : ℕ) (A : ℝ) (q : ℕ) :=
  mainMoment d A q / content d 1 ^ q

@[simp] theorem return_first (d : ℕ) (A : ℝ) : returnMoment d A 1 = A := by
  simp only [returnMoment,mainMoment,Nat.factorial_one,Nat.cast_one,one_mul,pow_one]
  rw [mul_comm,mul_div_cancel_right₀ _ (content_pos ..).ne']

theorem return_second {d : ℕ} (hd : d = 1 ∨ d = 2) {A : ℝ} (ha : 0 < A) :
    A^2 < returnMoment d A 2 := by
  rcases hd with rfl|rfl
  · rw [returnMoment,mainMoment,content_one,content_two]
    norm_num [Nat.factorial]
    nlinarith [mul_pos (sub_pos.mpr (show (2:ℝ) < π by linarith [Real.pi_gt_three]))
      (sq_pos_of_pos ha)]
  · norm_num [returnMoment,mainMoment,content,Nat.factorial]
    nlinarith [sq_pos_of_pos ha]

/-- Count normalized by J, with the same definition in both dimensions. -/
def ratio {Ω E : Type*} (d : ℕ) (Y : ℕ → Ω → E) (k : ℕ → E) (T : ℕ) (ω : Ω) :=
  countAt Y k 1 T ω / visitMass d T

theorem ratio_nonneg {Ω E : Type*} (d : ℕ) (Y : ℕ → Ω → E) (k : ℕ → E) (T : ℕ) (ω : Ω) :
    0 ≤ ratio d Y k T ω :=
  div_nonneg (countAt_nonneg _ _ (fun _ _ ↦ zero_le_one) _) (visitMass_nonneg ..)

theorem ratio_meas {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] {Y : ℕ → Ω → E} {T : ℕ}
    (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (d : ℕ) (k : ℕ → E) :
    Measurable (ratio d Y k T) :=
  (countAt_measurable hy k 1).div_const _

theorem ratio_integrable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] {Y : ℕ → Ω → E} {T : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hy : ∀ j ∈ Icc 1 T, Measurable (Y j)) (d : ℕ) (k : ℕ → E) (q : ℕ) :
    Integrable (fun ω ↦ ratio d Y k T ω ^ q) μ := by
  simp_rw [ratio,div_pow]
  exact (countAt_integrable hy k 1 q).div_const _

include H hk in
theorem ratio_moment [∀ z, IsProbabilityMeasure (μ z)]
    (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hn : Tendsto n l atTop) (q : ℕ) :
    Tendsto (fun z ↦ ∫ ω, ratio (Fintype.card κ) (Y z) (k z) (n z) ω ^ q ∂μ z)
      l (𝓝 (returnMoment (Fintype.card κ) (center V) q)) := by
  have ht := (central_moment H hk hd hn q).div (((mass_asymptotic hd).comp hn).pow q)
    (pow_ne_zero _ (content_pos ..).ne')
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with z hz
  simp only [Pi.div_apply,Function.comp_apply,ratio,div_pow]
  rw [integral_div,div_div_div_cancel_right₀ (pow_ne_zero _ (duration_pos _ hz).ne')]

end Occupation

end
end
end PolynomialVisits
