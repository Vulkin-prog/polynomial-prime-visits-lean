module

public import PolynomialVisits.LastMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform summed relative entropy with a nonvanishing final term -/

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
theorem restrict_counts (hn : Counts μ rate N 1 M) : Counts μ rate N 128 M := by
  have hs : Icc 128 M ⊆ Icc 1 M := Icc_subset_Icc (by decide) le_rfl
  exact ⟨fun a j hj ↦ hn.law a j (hs hj),
    fun a i j hi hj ↦ hn.inc a i j (hs hi) (hs hj),
    fun i j hi hj ↦ hn.coords i j (hs hi) (hs hj)⟩

theorem unit_rates (M : ℕ) : Rates (fun a j ↦ (rate a j:ℝ)) 128 M 1 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro a i hi
    have := (mem_Icc.mp hi).1
    simpa [rate] using (show 0 < i by omega)
  · intro a i j _ h _
    simpa [rate] using h
  intro a i hi _
  have hp : (0:ℝ) < i := Nat.cast_pos.mpr (by omega)
  simp [rate]
  exact le_of_eq (by field_simp)

def budget (K : ℝ) :=
  entropyBound (Fintype.card Unit) 1 128 32 (1/4) 1 0 (2*K) 1 40

theorem example_bound {K : ℝ} (hk : PoissonBounds projection 1 0 K)
    (hM : 1 ≤ M) (hn : Counts μ rate N 1 M)
    (hy : ∀ j ∈ Icc 1 M, Measurable (N () j)) :
    let Z := adjusted N M
    let m := target μ N M
    (∀ j ∈ Icc 1 M, FiniteKL (lawGrid μ (Z j)) (poissonWeight (m j))) ∧
    ∑ j ∈ Icc 1 M, distance μ Z m j ^ 2 ≤ ∑ j ∈ Icc 1 M, relative μ Z m j ∧
    ∑ j ∈ Icc 1 M, relative μ Z m j ≤ budget K ∧
    log 2 - exp (-2*M) ≤ relative μ Z m M := by
  have h := mem_Icc.mpr ⟨hM,le_rfl⟩
  have hm := hy M h
  have ht := increment_bounds hn hM
  have hw (j) (_ : j ∈ Icc 1 M) (i : Unit) :
      |(target μ N M j i:ℝ)-rate i j| ≤ 1 := by
    rw [target_eq hn hM,rate,NNReal.coe_natCast,add_sub_cancel_left,abs_of_nonneg ht.1]
    exact ht.2
  have hh := (restrict_counts hn).entropy_theorem (unit_rates M) (J := Icc 1 M)
    (m := target μ N M) (Z := adjusted N M) (D := 0)
    (Finset.Subset.refl _) (by norm_num : (0:ℝ) < 1/4)
    (fun j _ i ↦ by rw [rate,NNReal.coe_natCast]; linarith) (by norm_num)
    (by norm_num : (0:ℝ) < 1) (fun j _ a ↦ by simp [rate])
    (fun j hj a ↦ by cases a;exact hy j hj) (fun j hj ↦ adjusted_meas hm (hy j hj))
    (by norm_num : (0:ℝ) ≤ 32) (offset_moment hm) (offset_meas hm)
    (by simp [exact_fit]) (by norm_num)
    (fun j hj ↦ adjusted_matched hn hj hm (hy j hj))
    (fun j hj ↦ adjusted_fourth hn hj hm (hy j hj)) (fun j hj ↦ adjusted_atom hk hn hj) hw
  refine ⟨hh.1,hh.2.1,hh.2.2.1,?_⟩
  have ht' : (M:ℝ) ≤ target μ N M M () := by
    rw [target_eq hn hM]
    exact le_add_of_nonneg_right ht.1
  have hu : (0:ℝ) < M := Nat.cast_pos.mpr hM
  exact le_trans (sub_le_sub_left (exp_le_exp.mpr (by linarith :
    -2*(target μ N M M ():ℝ) ≤ -2*M)) _) (parity_lower (adjusted_matched hn h hm hm).toMassOne
    (hu.trans_le ht') (hh.1 M h) (adjusted_even μ N M))

end LastBit

end
end
end PolynomialVisits
