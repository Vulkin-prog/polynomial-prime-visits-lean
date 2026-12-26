module

public import PolynomialVisits.ArithmeticSetting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Single-coordinate tests on exact valuation cells -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}

def hitTest (r : ℝ) (H : Prop) := 1 + (r-1)*flag H

theorem hitTest_value (r : ℝ) (H : Prop) : hitTest r H = if H then r else 1 := by
  by_cases h : H <;> simp [hitTest,h,flag]

theorem hitTest_nonneg (hr : 0 ≤ r) (H : Prop) : 0 ≤ hitTest r H := by
  rw [hitTest_value];split <;> positivity

omit [Fintype ι] in
theorem hit_equiv (hp : p.Prime) (he : Cell P s p u z) (i : ι) :
    1 ≤ u i ↔ (p:ℤ) ∣ value P s z i := by
  have hh := cell_good he
  rw [←(cell_iff hp hh).mp he,←divides_value hp hh,pow_one]

theorem finite_test (hp : p.Prime) (hr : 0 ≤ r) (P : ι → ℤ[X]) (s : ι → ℤ)
    (i : ι) (V : Finset (ι → ℕ)) :
    ∑ u ∈ V, exactMass P s p u * hitTest r (1 ≤ u i) ≤ 1 + (r-1) * (hitRate P p i:ℝ) := by
  let k := V.sup high + 1
  have hk : 0 < k := Nat.succ_pos _
  have hn := pow_pos hp.pos k
  have hs : V ⊆ cube ι k := fun u h ↦ (mem_cube hk).mpr (Nat.lt_succ_iff.mpr (le_sup h))
  have hg (u : ι → ℕ) (hu : u ∈ V) :
      exactMass P s p u * hitTest r (1 ≤ u i) =
      (∑ z ∈ range (p^k), flag (Cell P s p u z) * hitTest r ((p:ℤ) ∣ value P s z i)) / (p^k:ℕ) := by
    rw [exactMass,←density_multiple (exact_period hp.pos P s u) hn
      (pow_dvd_pow _ ((mem_cube hk).mp (hs hu))),density,div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases h : Cell P s p u z
    · rw [hit_equiv hp h]
    simp [flag,h]
  rw [sum_congr rfl hg,←sum_div,sum_comm]
  have hw (z : ℕ) : ∑ u ∈ V, flag (Cell P s p u z) ≤ 1 := by
    have hu := sum_le_sum_of_subset_of_nonneg hs (f := fun u ↦ flag (Cell P s p u z))
      (fun _ _ _ ↦ (flag_bounds _).1)
    linarith [cube_partition hp hk P s z,(flag_bounds (AtLeast P s p k z)).1]
  rw [←rate_density hp P s i,←density_multiple (hit_period hp P s i) hn
    (dvd_pow_self _ hk.ne'),density]
  have he : (∑ z ∈ range (p^k), hitTest r ((p:ℤ) ∣ value P s z i)) / (p^k:ℕ) =
      1 + (r-1)*((∑ z ∈ range (p^k), flag ((p:ℤ) ∣ value P s z i))/(p^k:ℕ)) := by
    simp only [hitTest,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one,
      add_div,div_self (show ((p^k:ℕ):ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne'),mul_div_assoc]
  rw [←he]
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ ↦ ?_) (Nat.cast_nonneg _)
  rw [←Finset.sum_mul]
  exact mul_le_of_le_one_left (hitTest_nonneg hr _) (hw z)

end
end
end PolynomialVisits.Valuations
