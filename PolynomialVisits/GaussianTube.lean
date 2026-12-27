module

public import PolynomialVisits.ScalarShape
public import PolynomialVisits.FirstHit
public import PolynomialVisits.GaussianWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformly positive mass in a central interval of the increment law -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

open Matching Valuations
variable {V : Matrix Unit Unit ℝ} {a t K : ℝ} {m₀ : Unit → ℝ} {U : Ω → ℤ}

def Warm (V : Matrix Unit Unit ℝ) (a : ℝ) :=
  ∀ y, ‖y‖ ≤ 2 → 2*a ≤ gaussValue V y

theorem warm (hv : V.PosDef) : ∃ a : ℝ, 0 < a ∧ Warm V a := by
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0 : Unit → ℝ) 2).exists_isMinOn
    (Metric.nonempty_closedBall.mpr (by norm_num)) (Occupation.gaussValue_continuous V).continuousOn
  have hh : 0 < gaussValue V y := by
    have he := hv.det_pos
    unfold gaussValue; positivity
  refine ⟨gaussValue V y / 2,by positivity,fun z hz ↦ ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hy (show z ∈ Metric.closedBall (0 : Unit → ℝ) 2 by simpa using hz)

theorem tube_many (x : ℝ) (ht : 1 ≤ t) : √t ≤ ((tube x (2*√t)).card:ℝ) := by
  rw [tube,Int.card_Icc]
  have hh : (⌊x + 2*√t⌋+1-⌈x-2*√t⌉ : ℤ) ≤
      ((⌊x + 2*√t⌋+1-⌈x-2*√t⌉).toNat:ℤ) := by omega
  have he := (Int.cast_le (R := ℝ)).mpr hh
  push_cast at he
  linarith [one_le_sqrt.mpr ht,Int.lt_floor_add_one (x+2*√t),Int.ceil_lt_add_one (x-2*√t)]

theorem tube_lower (U : Ω → ℤ) (x : ℝ) (ht : 1 ≤ t) (ha : 0 < a)
    (hp : ∀ b : ℤ, |(b:ℝ)-x| ≤ 2*√t → a ≤ √t * hitProb μ U b) :
    a ≤ μ.real {z | |(U z:ℝ)-x| ≤ 2*√t} := by
  let E := fun b : ℤ ↦ {z | U z = b}
  have hh : (↑(tube x (2*√t)) : Set ℤ).PairwiseDisjoint E := by
    exact fun i _ j _ hij ↦ Set.disjoint_left.mpr fun z hi hj ↦ hij ((Eq.symm hi).trans hj)
  have he : {z | |(U z:ℝ)-x| ≤ 2*√t} = ⋃ b ∈ tube x (2*√t), E b := by
    ext z; simp [mem_tube,E]
  have h := zero_lt_one.trans_le ht
  apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos h)
  rw [he,measureReal_biUnion_finset hh (fun _ _ ↦ (Set.to_countable _).measurableSet),mul_sum]
  have hs := sum_le_sum (s := tube x (2*√t)) (fun b hb ↦ hp b (mem_tube.mp hb))
  rw [sum_const,nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_right (tube_many x ht) ha.le).trans hs

theorem gaussian_mass (ht : 1 ≤ t) (ha : 0 < a) (hv : Warm V a)
    (hK : (K/a)^2 ≤ t)
    (hp : ∀ b : ℤ, √t * |√t * hitProb μ U b -
      gaussValue V (Matching.center t m₀ (plain b))| ≤ K) :
    a ≤ μ.real {z | |(U z:ℝ)-t*m₀ ()| ≤ 2*√t} := by
  apply tube_lower _ _ ht ha
  intro b hb
  have he := zero_lt_one.trans_le ht
  have hh := sqrt_pos_of_pos he
  have hc : ‖Matching.center t m₀ (plain b)‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr ?_
    rintro ⟨⟩
    simp only [Matching.center,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,toRealVec,plain,
      Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hh)]
    rw [inv_mul_le_iff₀ hh,abs_sub_comm,mul_comm (√t)]
    exact hb
  have he' : K/a ≤ √t := (le_abs_self _).trans
    (by rw [←sqrt_sq_eq_abs]; exact sqrt_le_sqrt hK)
  have hl := le_of_mul_le_mul_left ((hp b).trans ((div_le_iff₀ ha).mp he')) hh
  linarith [hv _ hc,abs_le.mp hl]

end Short

end
end
end PolynomialVisits
