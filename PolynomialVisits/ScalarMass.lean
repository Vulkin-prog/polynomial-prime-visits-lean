module

public import PolynomialVisits.FourthPoisson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary variation bound for a single Poisson coordinate -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {s : ℝ≥0} {z : ℤ}

def atom (s : ℝ≥0) (z : ℤ) := if 0 ≤ z then mass s z.toNat else 0

@[simp] theorem atom_nat (s : ℝ≥0) (n : ℕ) : atom s n = mass s n := by simp [atom]

theorem atom_zero (s : ℝ≥0) (z : ℤ) (h : z ∉ Set.range Int.ofNat) : atom s z = 0 :=
  ite_eq_right fun hz ↦ h ⟨z.toNat,Int.toNat_of_nonneg hz⟩

theorem atom_nonneg (s : ℝ≥0) (z : ℤ) : 0 ≤ atom s z := by
  unfold atom mass
  split <;> positivity

theorem atom_sum (s : ℝ≥0) : HasSum (atom s) 1 := by
  apply (Int.ofNat_injective.hasSum_iff (atom_zero s)).mp
  refine (ProbabilityTheory.hasSum_one_poissonMeasure s).congr_fun fun n ↦ ?_
  exact atom_nat s n

theorem atom_var (s : ℝ≥0) : HasSum (fun z ↦ atom s z * ((z:ℝ)-s)^2) (s:ℝ) := by
  apply (Int.ofNat_injective.hasSum_iff
    (fun z hz ↦ by rw [atom_zero s z hz,zero_mul])).mp
  apply (Equiv.funUnique Unit ℕ).hasSum_iff.mp
  have hh := GridMean.central_two (fun _ : Unit ↦ s) ()
  unfold GridMean at hh
  refine hh.congr_fun fun x ↦ ?_
  change atom s (x ()) * (((x () : ℤ):ℝ)-s)^2 = _
  rw [atom_nat, Int.cast_natCast]
  simp [GridMean.z,poissonWeight]

theorem atom_previous (s : ℝ≥0) (z : ℤ) :
    (s:ℝ) * atom s (z-1) = atom s z * z := by
  by_cases hx : 0 ≤ z
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:ℤ) = z := ⟨z.toNat,Int.toNat_of_nonneg hx⟩
    cases n with
    | zero => simp [atom]
    | succ n =>
      rw [atom_nat, show ((n.succ : ℕ):ℤ)-1=(n:ℤ) by omega,atom_nat,Int.cast_natCast,
        Nat.cast_succ]
      exact (mass_succ s n).symm
  · rw [atom,ite_eq_right (by omega),atom,ite_eq_right hx,mul_zero,zero_mul]

theorem atom_score (s : ℝ≥0) (z : ℤ) :
    (s:ℝ) * |atom s z - atom s (z-1)| = √(atom s z) * √(atom s z * ((z:ℝ)-s)^2) := by
  rw [← abs_of_nonneg s.coe_nonneg, ← abs_mul, abs_of_nonneg s.coe_nonneg, mul_sub,
    atom_previous, mul_comm (s:ℝ), ← mul_sub, abs_mul, abs_of_nonneg (atom_nonneg _ _),
    abs_sub_comm, sqrt_mul (atom_nonneg _ _), ← mul_assoc, mul_self_sqrt (atom_nonneg _ _),
    sqrt_sq_eq_abs]

theorem atom_variation (hs : 0 < (s:ℝ)) (T : Finset ℤ) :
    ∑ x ∈ T, |atom s x - atom s (x-1)| ≤ 1 / √(s:ℝ) := by
  have h := atom_sum s
  have h' := atom_var s
  have hu := (h.summable.sum_le_tsum T fun _ _ ↦ atom_nonneg _ _).trans_eq h.tsum_eq
  have hh := (h'.summable.sum_le_tsum T fun _ _ ↦
    mul_nonneg (atom_nonneg _ _) (sq_nonneg _)).trans_eq h'.tsum_eq
  apply le_of_mul_le_mul_left _ hs
  rw [mul_sum]
  simp_rw [atom_score]
  refine (sum_sqrt_mul_sqrt_le T (atom_nonneg s)
    (fun x ↦ mul_nonneg (atom_nonneg _ _) (sq_nonneg _))).trans ?_
  refine (mul_le_mul (sqrt_le_sqrt hu) (sqrt_le_sqrt hh)
    (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_one,one_mul,mul_one_div,eq_div_iff (sqrt_pos.mpr hs).ne',mul_self_sqrt hs.le]

variable {ι : Type*} [Fintype ι]

theorem qMass_prod (t : ι → ℝ≥0) (x : ι → ℤ) : qMass t x = ∏ i, atom (t i) (x i) := by
  by_cases hx : ∀ i, 0 ≤ x i
  · rw [qMass_eq hx]
    exact prod_congr rfl fun i _ ↦ by rw [atom,ite_eq_left (hx i)];rfl
  · rw [qMass,extendCounts,ite_eq_right hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact (prod_eq_zero (mem_univ i) (by rw [atom,ite_eq_right hi])).symm

end
end
end PolynomialVisits
