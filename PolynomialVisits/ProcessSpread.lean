module

public import PolynomialVisits.StepLaw
public import PolynomialVisits.PoissonBounds
public import PolynomialVisits.FourthPoisson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The expected distance of a projected vector from its linear drift -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M j l h : ℕ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] {φ : (ι → ℤ) →+ (κ → ℤ)}
  {b : ι → ℝ} {D B E K : ℝ} {S : Finset ℕ}

def modelAt (φ : (ι → ℤ) →+ (κ → ℤ)) (N : ι → ℕ → Ω → ℕ) (j : ℕ) : Ω → κ → ℤ :=
  φ ∘ liftN N j

omit [DecidableEq ι] [IsProbabilityMeasure μ] [Fintype κ] in
theorem modelAt_measurable (φ : (ι → ℤ) →+ (κ → ℤ))
    (mx : ∀ i, Measurable (N i j)) : Measurable (modelAt φ N j) :=
  Measurable.of_discrete.comp (liftN_measurable mx)

def radiusAt (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (j : ℕ) (k : κ → ℤ) :=
  ‖toRealVec k - (j:ℝ) • realImage φ b‖

def spreadPrice (φ : (ι → ℤ) →+ (κ → ℤ)) (B D : ℝ) :=
  (1 + D + Fintype.card ι * (B+D)) * projectionSize φ

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem Counts.square_mean (hn : Counts μ r N L M) (hj : j ∈ Icc L M) :
    HasMean μ (fun ω ↦ ∑ i, ((N i j ω:ℝ)-r i j)^2) (∑ i, (r i j:ℝ)) := by
  let t (i : ι) := r i j
  have he : GridMean t (fun x ↦ ∑ i, ((x i:ℝ)-t i)^2) (∑ i, (t i:ℝ)) :=
    GridMean.sum (fun i _ ↦ GridMean.central_two t i)
  apply (HasMean.comp_iff (hn.vector_law hj) (fun x ↦ ∑ i, ((x i:ℝ)-t i)^2)).mpr
  rw [HasMean.discrete]
  exact HasSum.congr_fun he fun x ↦ by rw [weight_pi]

theorem spread_envelope {t : ι → ℝ≥0} (hr : LinearRange b t j B D)
    (φ : (ι → ℤ) →+ (κ → ℤ)) (x : ι → ℕ) :
    radiusAt φ b j (φ (asInt x)) ≤
      (√j + D + (1/√j) * ∑ i, ((x i:ℝ)-t i)^2) * projectionSize φ := by
  have hp := hr.start
  have hh : 0 < √(j:ℝ) := sqrt_pos.2 (zero_lt_one.trans_le hp)
  have hd := hr.pos
  rw [radiusAt,← realImage_int,← realImage_mul]
  apply realImage_dist φ (by positivity)
  intro i
  have hs : ((x i:ℝ)-t i)^2 ≤ ∑ a, ((x a:ℝ)-t a)^2 :=
    single_le_sum (f := fun a ↦ ((x a:ℝ)-t a)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  have he : |(x i:ℝ) - t i| ≤ √j + (1/√j) * ((x i:ℝ) - t i)^2 := by
    rw [one_div,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ hh]
    nlinarith [sq_abs ((x i:ℝ) - t i),sq_nonneg (|(x i:ℝ) - t i| - √j)]
  simp only [toRealVec,asInt,Int.cast_natCast]
  refine (abs_sub_le _ (t i:ℝ) _).trans ?_
  linarith only [he,hr.close i,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / √(j:ℝ))]

theorem Counts.spread (hn : Counts μ r N L M) (hj : j ∈ Icc L M)
    (mx : ∀ i, Measurable (N i j)) (hr : LinearRange b (fun i ↦ r i j) j B D)
    (φ : (ι → ℤ) →+ (κ → ℤ)) :
    Integrable (fun ω ↦ radiusAt φ b j (modelAt φ N j ω)) μ ∧
    (∫ ω, radiusAt φ b j (modelAt φ N j ω) ∂μ) ≤ spreadPrice φ B D * √j := by
  let c := projectionSize φ
  have hp := projectionSize_pos φ
  have h0 := hr.pos
  have h1 := hr.start
  have hh : 1 ≤ √(j:ℝ) := by simpa using sqrt_le_sqrt h1
  have hj' : 0 < √(j:ℝ) := zero_lt_one.trans_le hh
  have he := ((HasMean.one (μ := μ)).mul (√j+D)).add ((hn.square_mean hj).mul (1/√j))
  have hs := he.mul c
  simp only [mul_one] at hs
  have hb (ω : Ω) : radiusAt φ b j (modelAt φ N j ω) ≤
      c * (√j+D + 1/√j * ∑ i, ((N i j ω:ℝ)-r i j)^2) := by
    rw [mul_comm c]
    exact spread_envelope hr φ (fun i ↦ N i j ω)
  have hi : Integrable (fun ω ↦ radiusAt φ b j (modelAt φ N j ω)) μ := by
    have hrm : Measurable (fun ω ↦ radiusAt φ b j (modelAt φ N j ω)) :=
      (Measurable.of_discrete (f := radiusAt φ b j)).comp (modelAt_measurable φ mx)
    exact hs.1.mono' hrm.aestronglyMeasurable (Eventually.of_forall fun ω ↦
      by simpa [radiusAt] using hb ω)
  refine ⟨hi,(integral_mono hi hs.1 hb).trans (hs.2.le.trans ?_)⟩
  have hu := sum_le_sum (s := univ) (fun i _ ↦ hr.upper i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  rw [spreadPrice,mul_comm _ (projectionSize _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have heq : 1 / √j * ((Fintype.card ι:ℝ) * ((B+D)*j)) =
      Fintype.card ι * (B+D) * √j := by
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
    ring
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 / √(j:ℝ)),
    heq,mul_le_mul_of_nonneg_left hh h0]

end
end
end PolynomialVisits
