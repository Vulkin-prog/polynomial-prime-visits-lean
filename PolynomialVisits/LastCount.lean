module

public import PolynomialVisits.EvenEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact bounded shift determined by the final Poisson count -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LastBit
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Unit → ℕ → Ω → ℕ} {M j : ℕ} {r : Unit → ℝ≥0}

def rate (_ : Unit) (j : ℕ) : ℝ≥0 := j

def bit (N : Unit → ℕ → Ω → ℕ) (M : ℕ) (ω : Ω) := N () M ω % 2

def offset (N : Unit → ℕ → Ω → ℕ) (M : ℕ) (ω : Ω) (_ : Unit) : ℤ := bit N M ω

def total (N : Unit → ℕ → Ω → ℕ) (M j : ℕ) (ω : Ω) := N () j ω + bit N M ω

def adjusted (N : Unit → ℕ → Ω → ℕ) (M j : ℕ) (ω : Ω) (_ : Unit) : ℤ :=
  total N M j ω

def incrementMean (μ : Measure Ω) (N : Unit → ℕ → Ω → ℕ) (M : ℕ) :=
  ∫ ω, (bit N M ω:ℝ) ∂μ

def target (μ : Measure Ω) (N : Unit → ℕ → Ω → ℕ) (M j : ℕ) (_ : Unit) : ℝ≥0 :=
  (j:ℝ≥0) + (incrementMean μ N M).toNNReal

omit [MeasurableSpace Ω] in
theorem within_one (N : Unit → ℕ → Ω → ℕ) (M j : ℕ) (ω : Ω) :
    N () j ω ≤ total N M j ω ∧ total N M j ω ≤ N () j ω+1 := by
  unfold total bit
  omega

omit [MeasurableSpace Ω] in
theorem even_end (N : Unit → ℕ → Ω → ℕ) (M : ℕ) (ω : Ω) : Even (total N M M ω) := by
  rw [Nat.even_iff]
  unfold total bit
  omega

theorem exact_fit (μ : Measure Ω) (N : Unit → ℕ → Ω → ℕ) (M j : ℕ) :
    mismatch μ N (offset N M) (adjusted N M) j = 0 := by
  have he (ω : Ω) : adjusted N M j ω = liftN N j ω + offset N M ω := by
    funext a
    cases a
    simp [adjusted,total,liftN,offset]
  simp [mismatch,he]

theorem bit_meas (hm : Measurable (N () M)) : Measurable (bit N M) :=
  (Measurable.of_discrete (f := fun a : ℕ ↦ a%2)).comp hm

theorem total_meas (hm : Measurable (N () M)) (hj : Measurable (N () j)) :
    Measurable (total N M j) := hj.add (bit_meas hm)

theorem offset_meas (hm : Measurable (N () M)) : Measurable (offset N M) :=
  Measurable.of_eval fun _ ↦ (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp (bit_meas hm)

theorem adjusted_meas (hm : Measurable (N () M)) (hj : Measurable (N () j)) :
    Measurable (adjusted N M j) :=
  Measurable.of_eval fun _ ↦ (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp
    (total_meas hm hj)

theorem offset_moment (hm : Measurable (N () M)) : ShiftMoment μ (offset N M) 32 := by
  let f := fun ω ↦ (32:ℝ)^length₁ (offset N M ω)
  have he (ω) : f ω ≤ 32 := by
    have hh : bit N M ω ≤ 1 := by unfold bit;omega
    simpa [f,length₁,offset] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) hh
  have h : Integrable f μ := (integrable_const (32:ℝ)).mono'
    ((Measurable.of_discrete (f := fun u : Unit → ℤ ↦ (32:ℝ)^length₁ u)).comp
      (offset_meas hm)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      change ‖f ω‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f;positivity)]
      exact he ω)
  exact ⟨h,by simpa using integral_mono h (integrable_const (32:ℝ)) he⟩

theorem integer_mean {Y : Ω → ℕ} (hm : Measurable Y) (f : ℕ → ℝ) {a : ℝ} :
    HasMean μ (fun ω ↦ f (Y ω)) a ↔ HasSum (fun n ↦ μ.real {ω | Y ω = n} * f n) a := by
  have hl : HasLaw Y (μ.map Y) μ := ⟨hm.aemeasurable,rfl⟩
  rw [HasMean.comp_iff hl f,HasMean.discrete]
  have he (n : ℕ) : (μ.map Y).real {n} = μ.real {ω | Y ω = n} :=
    (hl.measureReal_eq (p := fun v ↦ v = n) (measurableSet_singleton n)).symm
  simp_rw [he]

omit [IsProbabilityMeasure μ] in
theorem single_mean (hn : Counts μ rate N 1 M) (hj : j ∈ Icc 1 M) :
    HasMean μ (fun ω ↦ (N () j ω:ℝ)) j := by
  rw [HasMean.comp_iff (hn.law () j hj) (fun n ↦ (n:ℝ)),HasMean.discrete]
  apply (Equiv.funUnique Unit ℕ).hasSum_iff.mp
  have hh := GridMean.coord (fun _ : Unit ↦ rate () j) ()
  unfold GridMean at hh
  simpa [poissonWeight,Function.comp_def,poissonMeasure_real_singleton,rate,mass] using hh

theorem bit_mean (hn : Counts μ rate N 1 M) (hM : 1 ≤ M) :
    HasMean μ (fun ω ↦ (bit N M ω:ℝ)) ((1-exp (-2*M))/2) := by
  have he : HasMean μ (fun ω ↦ (-1:ℝ)^(N () M ω)) (exp (-2*M)) := by
    rw [HasMean.comp_iff (hn.law () M (mem_Icc.mpr ⟨hM,le_rfl⟩))
      (fun n ↦ (-1:ℝ)^n),HasMean.discrete]
    simpa [poissonMeasure_real_singleton,rate,mass] using signed_sum M
  refine ((HasMean.one.sub he).mul (1/2)).congr ?_ (by ring)
  intro ω
  rw [Signs.parity_power (rfl : N () M ω % 2 = _)]
  unfold bit
  have h : N () M ω % 2 = 0 ∨ N () M ω % 2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> norm_num

theorem increment_bounds (hn : Counts μ rate N 1 M) (hM : 1 ≤ M) :
    0 ≤ incrementMean μ N M ∧ incrementMean μ N M ≤ 1 := by
  rw [incrementMean,(bit_mean hn hM).2]
  have := exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) M] : -2*(M:ℝ) ≤ 0)
  constructor <;> linarith [exp_pos (-2*M)]

theorem target_eq (hn : Counts μ rate N 1 M) (hM : 1 ≤ M) (j : ℕ) (i : Unit) :
    (target μ N M j i:ℝ) = j + incrementMean μ N M := by
  rw [target,NNReal.coe_add,NNReal.coe_natCast,Real.coe_toNNReal _ (increment_bounds hn hM).1]

omit [IsProbabilityMeasure μ] in
theorem grid_eq (μ : Measure Ω) (N : Unit → ℕ → Ω → ℕ) (M j : ℕ) (x : Unit → ℕ) :
    lawGrid μ (adjusted N M j) x = μ.real {ω | total N M j ω = x ()} := by
  have he (ω : Ω) : adjusted N M j ω = asInt x ↔ total N M j ω = x () := by
    refine ⟨fun h ↦ Int.ofNat_inj.mp (congrFun h ()),fun h ↦ ?_⟩
    funext a
    cases a
    simp [asInt,adjusted,h]
  simp only [lawGrid,he]

theorem grid_sum (hm : Measurable (N () M)) (hj : Measurable (N () j))
    (f : ℕ → ℝ) {a : ℝ} (hh : HasMean μ (fun ω ↦ f (total N M j ω)) a) :
    HasSum (fun x ↦ lawGrid μ (adjusted N M j) x * f (x ())) a := by
  have he := (integer_mean (total_meas hm hj) f).mp hh
  have hu := (Equiv.funUnique Unit ℕ).hasSum_iff.mpr he
  simpa [grid_eq,Function.comp_def] using hu

theorem adjusted_matched (hn : Counts μ rate N 1 M) (hj : j ∈ Icc 1 M)
    (hm : Measurable (N () M)) (hy : Measurable (N () j)) :
    Matched (lawGrid μ (adjusted N M j)) (target μ N M j) := by
  have hM := (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2
  refine ⟨⟨fun _ ↦ measureReal_nonneg,?_⟩,?_⟩
  · simpa only [mul_one] using grid_sum hm hy (fun _ ↦ 1) (HasMean.one (μ := μ))
  intro i
  cases i
  rw [target_eq hn hM]
  apply grid_sum hm hy (fun n ↦ (n:ℝ))
  have hb : HasMean μ (fun ω ↦ (bit N M ω:ℝ)) (incrementMean μ N M) :=
    ⟨(bit_mean hn hM).1,rfl⟩
  simpa [total] using (single_mean hn hj).add hb

theorem adjusted_even (μ : Measure Ω) (N : Unit → ℕ → Ω → ℕ) (M : ℕ)
    (x : Unit → ℕ) (hx : 0 < lawGrid μ (adjusted N M M) x) : Even (x ()) := by
  rw [grid_eq] at hx
  by_contra h
  have he : {ω | total N M M ω = x ()} = ∅ := by
    ext ω
    exact iff_of_false (fun he ↦ h ((show total N M M ω = x () from he) ▸ even_end N M ω)) (by simp)
  simp [he] at hx

end LastBit

end
end
end PolynomialVisits
