module

public import PolynomialVisits.LastCount
public import PolynomialVisits.FourthPoisson
public import PolynomialVisits.PoissonBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Atom and fourth-moment estimates for the parity example -/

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

omit [IsProbabilityMeasure μ] in
theorem fourth_mean (hn : Counts μ rate N 1 M) (hj : j ∈ Icc 1 M) :
    HasMean μ (fun ω ↦ ((N () j ω:ℝ)-j)^4) (j+3*(j:ℝ)^2) := by
  rw [HasMean.comp_iff (hn.law () j hj) (fun n ↦ ((n:ℝ)-j)^4),HasMean.discrete]
  apply (Equiv.funUnique Unit ℕ).hasSum_iff.mp
  have hh := GridMean.central_four (fun _ : Unit ↦ rate () j) ()
  unfold GridMean at hh
  simpa [poissonWeight,GridMean.z,Function.comp_def,poissonMeasure_real_singleton,rate,mass] using hh

theorem shift_fourth {a b : ℝ} (hb : |b| ≤ 1) : (a+b)^4 ≤ 8*(a^4+1) := by
  have h : (a+b)^2 ≤ 2*(a^2+1) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hh
    nlinarith [sq_nonneg (a-b)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (a^2-1)]

theorem adjusted_fourth (hn : Counts μ rate N 1 M) (hj : j ∈ Icc 1 M)
    (hm : Measurable (N () M)) (hy : Measurable (N () j)) :
    Fourth (lawGrid μ (adjusted N M j)) (fun i ↦ target μ N M j i) j 40 := by
  have hM := (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2
  let f (n : ℕ) := ((n:ℝ)-target μ N M j ())^4
  let b := fun ω ↦ 8*(((N () j ω:ℝ)-j)^4+1)
  have he (ω) : f (total N M j ω) ≤ b ω := by
    have h₀ := increment_bounds hn hM
    have h₁ : (bit N M ω:ℝ) ≤ 1 := by exact_mod_cast (show bit N M ω ≤ 1 by unfold bit;omega)
    have h₂ : |(bit N M ω:ℝ)-incrementMean μ N M| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (bit N M ω)],by linarith⟩
    rw [show f (total N M j ω) = ((N () j ω:ℝ)-j+((bit N M ω:ℝ)-incrementMean μ N M))^4 by
      unfold f
      rw [total,target_eq hn hM,Nat.cast_add];ring]
    exact shift_fourth h₂
  have hh : HasMean μ b (8*(j+3*(j:ℝ)^2+1)) :=
    ((fourth_mean hn hj).add HasMean.one).mul 8
  have hi : Integrable (fun ω ↦ f (total N M j ω)) μ := hh.1.mono'
    ((Measurable.of_discrete (f := f)).comp (total_meas hm hy)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f;positivity)]
      exact he ω)
  have hs := grid_sum hm hy f (a := ∫ ω, f (total N M j ω) ∂μ) ⟨hi,rfl⟩
  intro T
  have hg (x : Unit → ℕ) : distanceSq (fun i ↦ target μ N M j i) x ^ 2 = f (x ()) := by
    simp [distanceSq,f,←pow_mul]
  simp_rw [hg]
  refine (hs.summable.sum_le_tsum T (fun x _ ↦ mul_nonneg measureReal_nonneg
    (by unfold f;positivity))).trans (hs.tsum_eq.trans_le ((integral_mono hi hh.1 he).trans ?_))
  rw [hh.2]
  have hw : (1:ℝ) ≤ j := Nat.one_le_cast.mpr (mem_Icc.mp hj).1
  nlinarith

abbrev projection := AddMonoidHom.id (Unit → ℤ)

theorem identity_real (u : (Unit → ℤ) → ℝ) : pushMass projection u = u := by
  funext k
  let y : projection ⁻¹' ({k} : Set (Unit → ℤ)) := ⟨k,rfl⟩
  rw [pushMass,tsum_eq_single y]
  intro x hx
  exact False.elim (hx (Subtype.ext x.property))

omit [IsProbabilityMeasure μ] in
theorem single_atom {K : ℝ} (hk : PoissonBounds projection 1 0 K)
    (hn : Counts μ rate N 1 M) (hj : j ∈ Icc 1 M) (n : ℕ) :
    μ.real {ω | N () j ω = n} * √(j:ℝ) ≤ K := by
  have he : LinearRange (fun _ : Unit ↦ 1) (fun _ ↦ rate () j) j 1 0 :=
    ⟨Nat.one_le_cast.mpr (mem_Icc.mp hj).1,le_rfl,fun _ ↦ le_rfl,fun _ ↦ le_rfl,
      by simp [rate]⟩
  have ht := hk.peak he (asInt (fun _ ↦ n))
  rw [identity_real,qMass_asInt] at ht
  have hh : μ.real {ω | N () j ω = n} = (poissonMeasure (rate () j)).real {n} :=
    (hn.law () j hj).measureReal_eq (p := fun v ↦ v = n) (measurableSet_singleton n)
  rw [hh,poissonMeasure_real_singleton,mul_comm]
  simpa [poissonWeight,mass] using ht

theorem adjusted_atom {K : ℝ} (hk : PoissonBounds projection 1 0 K)
    (hn : Counts μ rate N 1 M) (hj : j ∈ Icc 1 M) (x : Unit → ℕ) :
    lawGrid μ (adjusted N M j) x * (√(j:ℝ))^Fintype.card Unit ≤ 2*K := by
  have hs : {ω | total N M j ω = x ()} ⊆
      {ω | N () j ω = x ()} ∪ {ω | N () j ω = x () - 1} := by
    intro ω hω
    have hh := within_one N M j ω
    change total N M j ω = x () at hω
    change N () j ω = x () ∨ N () j ω = x () - 1
    omega
  rw [grid_eq,Fintype.card_unit,pow_one,two_mul]
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono hs).trans (measureReal_union_le _ _))
    (sqrt_nonneg _)).trans ?_
  rw [add_mul]
  exact add_le_add (single_atom hk hn hj _) (single_atom hk hn hj _)

end LastBit

end
end
end PolynomialVisits
