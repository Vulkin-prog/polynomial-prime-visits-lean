module

public import PolynomialVisits.SievedInterval
public import PolynomialVisits.PrimeWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic bands in log p and their density bounds -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {N n p : ℕ} {S T : Finset ℕ} {H C : ℝ} {x : ℕ → ℝ}

def Band (T : Finset ℕ) (H : ℝ) (n : ℕ) : Prop :=
  ∀ p ∈ T, (H / 2^n)/2 < log p ∧ log p ≤ H / 2^n

theorem choose_band {a : ℝ} (ha : 0 < a) (hh : a ≤ H) :
    ∃ n : ℕ, (H / 2^n)/2 < a ∧ a ≤ H / 2^n := by
  have he : ∃ n : ℕ, H / 2^n < a := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (H/a) (one_lt_two (α := ℝ))
    exact ⟨n,(div_lt_iff₀ (by positivity)).mpr
      (by rw [mul_comm];exact (div_lt_iff₀ ha).mp hn)⟩
  have h₁ := Nat.find_spec he
  cases h : Nat.find he with
  | zero => rw [h,pow_zero,div_one] at h₁;exact (hh.not_gt h₁).elim
  | succ n =>
    rw [h,pow_succ] at h₁
    have e : H / (2^n * 2) = H / 2^n / 2 := by field_simp
    rw [e] at h₁
    exact ⟨n,h₁,le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega))⟩

theorem bands_exist (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ H) :
    ∃ (n : ℕ) (B : Fin n → Finset ℕ), univ.biUnion B = T ∧
      (Set.univ : Set (Fin n)).PairwiseDisjoint B ∧ ∀ i, Band (B i) H i := by
  have hx (p : ℕ) : ∃ i : ℕ, p ∈ T → (H / 2^i)/2 < log p ∧ log p ≤ H / 2^i := by
    by_cases h : p ∈ T
    · obtain ⟨i,hi⟩ := choose_band (log_pos (by exact_mod_cast (hp p h).one_lt)) (hb _ h)
      exact ⟨i,fun _ ↦ hi⟩
    exact ⟨0,fun h' ↦ (h h').elim⟩
  choose v hv using hx
  let B (i : Fin (T.sup v + 1)) := T.filter (fun p ↦ v p = i)
  refine ⟨_,B,?_,?_,?_⟩
  · ext p
    rw [mem_biUnion]
    exact ⟨fun ⟨_,_,hi⟩ ↦ (mem_filter.mp hi).1,
      fun h ↦ ⟨⟨v p,Nat.lt_succ_iff.mpr (le_sup h)⟩,mem_univ _,mem_filter.mpr ⟨h,rfl⟩⟩⟩
  · intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦
      h (Fin.ext ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  · intro i p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    rw [← h₂]
    exact hv p h₁

theorem log_cost (hh : 0 ≤ H) (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ H) :
    ∑ p ∈ T, log p * (p:ℝ)⁻¹ ≤ 2*H := by
  have he : 1 ≤ exp H := one_le_exp_iff.mpr hh
  have ht := Nat.floor_pos.mpr he
  have hs : T ⊆ ⌊exp H⌋₊.primesLE := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor <| (log_le_iff_le_exp
      (Nat.cast_pos.mpr (hp p h).pos)).mp (hb p h),hp p h⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ ↦
    mul_nonneg (log_natCast_nonneg p) (by positivity)))
    ((IdealSums.log_primes_le ht).trans ?_)
  exact mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (Nat.cast_pos.mpr ht)).mpr
    (Nat.floor_le (exp_pos _).le)) zero_le_two

theorem total_density {h : ℝ} (hh : 0 < h) (hH : 0 ≤ H)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, h ≤ log p ∧ log p ≤ H)
    (hC : 0 ≤ C) (hx : ∀ p ∈ T, x p ≤ C * (p:ℝ)⁻¹) :
    h * (∑ p ∈ T, x p) ≤ C * (2*H) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_cost hH hp
    (fun p h ↦ (hb p h).2)) hC)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun p h ↦ le_trans (mul_le_mul_of_nonneg_left (hx p h) hh.le) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hb p h).1 (by positivity)) hC

theorem Band.density (h : Band T H n) (hH : 0 < H) (hp : ∀ p ∈ T, p.Prime)
    (hC : 0 ≤ C) (hx : ∀ p ∈ T, x p ≤ C * (p:ℝ)⁻¹) :
    ∑ p ∈ T, x p ≤ 4*C := by
  have hh : 0 < (H / 2^n)/2 := by positivity
  have hu := total_density hh (by positivity : 0 ≤ H / 2^n) hp
    (fun p hp ↦ ⟨(h p hp).1.le,(h p hp).2⟩) hC hx
  apply le_of_mul_le_mul_left _ hh
  linarith

end
end
end PolynomialVisits.Relative
