module

public import PolynomialVisits.RemoveSmall
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic growth and the number of large primes in the square tail -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open Relative
variable {η C A δ : ℝ} {d p K : ℕ} {g : ℕ → ℝ}
variable {D : ℝ}

theorem quadratic_growth (hd : P.natDegree ≤ 2) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x : ℝ, 1 ≤ x → ∀ n ∈ dyad x, (sizeValue P n:ℝ) ≤ (D*x)^2 := by
  let c := ∑ i ∈ range (P.natDegree+1), |(P.coeff i:ℝ)|
  have hc : 0 ≤ c := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨1+4*c,by linarith,?_⟩
  intro x hx n hn
  have hn' := (mem_dyad (zero_le_one.trans hx)).mp hn
  rw [sizeValue,←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,eval_eq_sum_range,Int.cast_sum]
  have hw : ∀ i ∈ range (P.natDegree+1),
      |((P.coeff i * (n:ℤ)^i:ℤ):ℝ)| ≤ |(P.coeff i:ℝ)| * (2*x)^2 := by
    intro i hi
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg n) hn'.2 i).trans
      (pow_le_pow_right₀ (by linarith) ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hd)))
      (abs_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hw).trans ?_)
  rw [←sum_mul]
  change c * (2*x)^2 ≤ _
  rw [mul_pow,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg c]) (sq_nonneg _)

def largePrimes (x D : ℝ) (j : ℕ) := primeBand (cutAt x j) (D*x)

theorem large_iff (hx : 0 < x) (hD : 0 ≤ D) :
    p ∈ largePrimes x D j ↔ p.Prime ∧ cutAt x j < (p:ℝ) ∧ (p:ℝ) ≤ D*x :=
  mem_primeBand (rpow_nonneg hx.le _) (mul_nonneg hD hx.le)

theorem large_card (hx : 1 < x) (hD : 0 ≤ D) (j : ℕ) :
    (largePrimes x D j).card * log (cutAt x j) ≤ log 4 * (D*x) := by
  have hx' := zero_lt_one.trans hx
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (mul_nonneg hD hx'.le))
  rw [Chebyshev.theta_eq_sum_primesLE,←nsmul_eq_mul,←sum_const]
  refine (sum_le_sum (g := fun p : ℕ ↦ log p) (s := largePrimes x D j) ?_).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p h _ ↦ ?_))
  · intro p hp
    exact log_le_log (zero_lt_one.trans (lower_cut hx _)) ((large_iff hx' hD).mp hp).2.1.le
  exact log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp h).2.one_le)

theorem large_inverses (hx : 1 < x) (hD : 0 ≤ D) (hxD : D ≤ x) (j : ℕ) :
    (∑ p ∈ largePrimes x D j, 1/(p:ℝ)^2) * log (cutAt x j) ≤ 8*(2+j)+4 := by
  have hx' := zero_lt_one.trans hx
  have hs : largePrimes x D j ⊆ observed (log x) j 2 := by
    intro p hp
    obtain ⟨hp,hh,he⟩ := (large_iff hx' hD).mp hp
    rw [mem_observed,mul_two,exp_add,exp_log hx']
    exact ⟨hp,hh,he.trans (mul_le_mul_of_nonneg_right hxD hx'.le)⟩
  rw [sum_mul]
  refine le_trans ?_ (reciprocal_full (log_pos hx) (by norm_num : (1:ℝ) ≤ 2) (Nat.cast_nonneg j))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity))
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hp,hp',_⟩ := (large_iff hx' hD).mp hp
  have ht := log_le_sub_one_of_pos (zero_lt_one.trans (lower_cut hx j))
  have hi : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  exact (mul_le_mul_of_nonneg_left (show log (cutAt x j) ≤ p by linarith)
    (by positivity : 0 ≤ 1/(p:ℝ)^2)).trans_eq (by field_simp)

theorem one_square (H : RootLimit (singlePoly P) C) (x : ℝ) (hp : p.Prime) :
    ∑ n ∈ dyad x, flag (p^2 ∣ sizeValue P n) ≤ (dyad x).card * (C/(p:ℝ)^2) + C := by
  let f := fun z ↦ flag (AtLeast (singlePoly P) (shiftsAt x) p 2 z)
  have he (z) : flag (p^2 ∣ sizeValue P (origin x z)) = f z := by
    unfold f
    apply congrArg flag
    rw [AtLeast,show (∃ i : Unit, (p:ℤ)^2 ∣ value (singlePoly P) (shiftsAt x) z i)
      ↔ (p:ℤ)^2 ∣ value (singlePoly P) (shiftsAt x) z () from
        ⟨fun ⟨_,h⟩ ↦ h,fun h ↦ ⟨(),h⟩⟩,eval_origin,
      ←Nat.cast_pow,← Int.dvd_natAbs,Int.natCast_dvd_natCast]
    rfl
  have hw : ∑ n ∈ dyad x, flag (p^2 ∣ sizeValue P n) =
      ∑ z ∈ range (dyad x).card, f z := by
    symm
    refine sum_bij' (fun a _ ↦ origin x a) (fun n _ ↦ n - ⌊x⌋₊ - 1)
      (fun a h ↦ in_interval h) ?_ ?_ ?_ (fun a _ ↦ (he a).symm)
    · intro n h
      rw [dyad,mem_Ioc] at h
      rw [dyad,Nat.card_Ioc,mem_range]
      omega
    · intro a _
      unfold origin
      omega
    intro n h
    rw [dyad,mem_Ioc] at h
    unfold origin
    omega
  rw [hw]
  have hb : Relative.density (p^2) f ≤ C/(p:ℝ)^2 := H.bound _ hp (by decide)
  have hu := (abs_le.mp ((upper_period hp.pos (singlePoly P) (shiftsAt x) 2).range_error
    (dyad x).card)).2
  rw [Nat.cast_pow] at hu
  have hi : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hn := (le_div_iff₀' (by positivity : 0 < (p:ℝ)^2)).mp hb
  unfold f at *
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (dyad x).card)]

end Signs

end
end
end PolynomialVisits
