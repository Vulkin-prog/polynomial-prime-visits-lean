module

public import PolynomialVisits.GaussianTube
public import PolynomialVisits.PathComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sufficient one-time and increment bounds on the independent-prime path -/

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
variable {V : Matrix Unit Unit ℝ} {a t K d Z : ℝ} {v : Unit → ℝ} {U : Ω → ℤ}

def Local (μ : Measure Ω) (U : Ω → ℤ) (t : ℝ) (v : Unit → ℝ)
    (V : Matrix Unit Unit ℝ) (K : ℝ) :=
  ∀ x : ℤ, √t * |√t * hitProb μ U x - gaussValue V (Matching.center t v (plain x))| ≤ K

structure Calibrated (V : Matrix Unit Unit ℝ) (Z d K C : ℝ) : Prop where
  start : 1 ≤ Z
  wait : Z ≤ C
  short : 4*Z^2 ≤ C
  kernels : ∀ i, i ≤ 2 → kernelPrice Unit d i ≤ C
  price : K ≤ C
  lower : ∃ a : ℝ, 0 < a ∧ Warm V a ∧ (K/a)^2 ≤ C ∧ a⁻¹ ≤ C

theorem calibrate (hv : V.PosDef) (hz : 1 ≤ Z) (d K : ℝ) :
    ∃ C, Calibrated V Z d K C := by
  obtain ⟨a,ha,hh⟩ := warm hv
  suffices hh' : ∀ᶠ C : ℝ in atTop, Calibrated V Z d K C from hh'.exists
  have he : ∀ᶠ C : ℝ in atTop, ∀ i : Fin 3, kernelPrice Unit d i.val ≤ C :=
    eventually_all.mpr fun _ ↦ eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop Z, eventually_ge_atTop (4*Z^2),he,
    eventually_ge_atTop K,eventually_ge_atTop ((K/a)^2),eventually_ge_atTop a⁻¹]
    with C h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨hz,h₁,h₂,fun i hi ↦ h₃ ⟨i,by omega⟩,h₄,⟨a,ha,hh,h₅,h₆⟩⟩

variable (q : Calibrated V Z d K C)
include q

theorem Calibrated.positive : 0 < C := zero_lt_one.trans_le (q.start.trans q.wait)

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem Calibrated.small (U : Ω → ℤ) (ht : 1 ≤ t) (ht' : t ≤ Z) :
    Shape (hitProb μ U) t C :=
  short_shape U ht ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ht)
    ht' 2) (by norm_num : (0:ℝ) ≤ 4)).trans q.short)

theorem Calibrated.center (_hi : i < j) (hj : j < n) (ht : C ≤ (j:ℝ)-i)
    (hg : Local μ (X j-X i) ((j:ℝ)-i) v V K) :
    1 ≤ C * μ.real (centered X (v ()) (2*√n) i j) := by
  obtain ⟨a,ha,hv,h₁,h₂⟩ := q.lower
  have hh := gaussian_mass ((q.start.trans q.wait).trans ht) ha hv (h₁.trans ht) hg
  have he : (j:ℝ)-i ≤ n := (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hj.le)
  have hc : a ≤ μ.real (centered X (v ()) (2*√n) i j) :=
    hh.trans (measureReal_mono (fun _ hz ↦ le_trans hz
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (by norm_num))))
  exact (inv_mul_cancel₀ ha.ne').symm.trans_le (mul_le_mul h₂ hc ha.le q.positive.le)

theorem Calibrated.path (hn : 1 ≤ n) (ht : (n:ℝ) ≤ T)
    (level : ∀ i : ℕ, i < n → Shape (hitProb μ (X i)) (T+i) C)
    (past' : ∀ i j, i < j → j < n → IndepFun (past X i) (X j-X i) μ)
    (inc : ∀ i j, i < j → j < n → Z ≤ (j:ℝ)-i →
      Shape (hitProb μ (X j-X i)) ((j:ℝ)-i) C ∧ Local μ (X j-X i) ((j:ℝ)-i) v V K) :
    Regular μ X T (v ()) C n := by
  have he (i j : ℕ) (hij : i < j) (hj : j < n) :
      Shape (hitProb μ (X j-X i)) ((j:ℝ)-i) C := by
    rcases le_total Z ((j:ℝ)-i) with h|h
    · exact (inc i j hij hj h).1
    have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    exact q.small _ (by linarith) h
  refine ⟨⟨hn,ht,q.start.trans q.wait,?_,past',fun i j h hj ↦ (he i j h hj).grad,?_⟩,
    ?_,fun i j h hj ↦ (he i j h hj).atom,fun i j h hj ↦ (he i j h hj).bend⟩
  · intro i hi k
    exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt
      (le_add_of_nonneg_right (Nat.cast_nonneg _))) (hit_nonneg _ _ _)).trans ((level i hi).atom k)
  · intro i j h hj hu
    exact q.center h hj hu (inc i j h hj (q.wait.trans hu)).2
  intro i hi k l
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (abs_nonneg _)).trans ((level i hi).grad k l)

variable {α : Type*} [Countable α] [MeasurableSpace α]
  {ν : α → ℝ} {ν' : Measure α} {Y₀ : α → Unit → ℤ} {X₀ : α → ℤ}
  {F : ℝ}

theorem Calibrated.from_fourier (hK : K = inversionPrice Unit d F)
    (Q : FourierControl ν Y₀ v V t d F 1)
    (he : ∀ E : Set α, ν'.real E = prob ν (fun z ↦ z ∈ E))
    (hX : ∀ z, Y₀ z () = X₀ z) :
    Shape (hitProb ν' X₀) t C ∧ Local ν' X₀ t v V K := by
  have hh (k : ℤ) : prob ν (fun z ↦ Y₀ z = plain k) = hitProb ν' X₀ k := by
    rw [hitProb,he]
    simp only [Set.mem_ofPred_eq,plain,funext_iff,forall_const,hX]
  refine ⟨smooth_shape Q hh q.kernels,fun k ↦ ?_⟩
  have ha := Q.local_limit (plain k) (.inl rfl)
  rwa [Fintype.card_unit,pow_one,hh,←hK] at ha

end Short

end
end
end PolynomialVisits
