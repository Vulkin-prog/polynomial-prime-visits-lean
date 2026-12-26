module

public import PolynomialVisits.ValuationCells
public import PolynomialVisits.PeriodError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cylinder probabilities of the independent-prime model -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}

def exactMass (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (u : ι → ℕ) :=
  density (p^(high u+1)) (fun z ↦ flag (Cell P s p u z))

def upperMass {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (p k : ℕ) :=
  density (p^k) (fun z ↦ flag (AtLeast P s p k z))

omit [Fintype ι] in
theorem value_classes (hq : 0 < q) (he : a ≡ b [MOD q]) (i : ι) :
    (q:ℤ) ∣ value P s a i ↔ (q:ℤ) ∣ value P s b i := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [value,value,←mem_residueRoots,←mem_residueRoots]
  push_cast
  rw [(ZMod.natCast_eq_natCast_iff a b q).mpr he]

omit [Fintype ι] in
theorem power_classes (hp : 0 < p) (he : a ≡ b [MOD q])
    (hd : p^k ∣ q) (i : ι) :
    (p:ℤ)^k ∣ value P s a i ↔ (p:ℤ)^k ∣ value P s b i := by
  rw [←Nat.cast_pow]
  exact value_classes (pow_pos hp _) (he.of_dvd hd) i

omit [Fintype ι] in
theorem upper_period (hp : 0 < p) (P : ι → ℤ[X]) (s : ι → ℤ) (k : ℕ) :
    Period (p^k) (fun z ↦ flag (AtLeast P s p k z)) := by
  refine ⟨pow_pos hp _,fun _ ↦ (flag_bounds _).1,fun a b he ↦ congrArg flag ?_⟩
  exact propext (exists_congr fun i ↦ power_classes hp he (dvd_refl _) i)

theorem exact_period (hp : 0 < p) (P : ι → ℤ[X]) (s : ι → ℤ) (u : ι → ℕ) :
    Period (p^(high u+1)) (fun z ↦ flag (Cell P s p u z)) := by
  refine ⟨pow_pos hp _,fun _ ↦ (flag_bounds _).1,fun a b he ↦ congrArg flag ?_⟩
  refine propext (forall_congr' fun i ↦ and_congr ?_ (not_congr ?_))
  · exact power_classes hp he (pow_dvd_pow _ (Nat.le_succ_of_le (le_high _ _))) i
  exact power_classes hp he (pow_dvd_pow _ (Nat.succ_le_succ (le_high _ _))) i

theorem upperMass_card (P : ι → ℤ[X]) (s : ι → ℤ) (p k : ℕ) :
    upperMass P s p k = ((familyRoots P s (p^k)).card:ℝ) / ↑(p^k) := by
  rw [upperMass,density]
  have he : familyRoots P s (p^k) =
      (range (p^k)).filter (fun z ↦ AtLeast P s p k z) := by
    ext z
    rw [mem_familyRoots,mem_filter,mem_range,Nat.cast_pow]
    rfl
  have hh : ((familyRoots P s (p^k)).card:ℝ) = ∑ _ ∈ familyRoots P s (p^k), (1:ℝ) := by
    simp
  rw [hh,he,sum_filter]
  rfl

theorem exact_zero (P : ι → ℤ[X]) (s : ι → ℤ) (hp : 0 < p) :
    exactMass P s p 0 = 1 - upperMass P s p 1 := by
  have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [exactMass,high_zero.mpr rfl,zero_add,pow_one,upperMass,density,cell_zero,flag_not]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sub_div,div_self hp']

theorem _root_.PolynomialVisits.Family.upper_bound (H : Family P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ι → ℤ) {p k : ℕ}, p.Prime → 0 < k →
      upperMass P s p k ≤ C / (p:ℝ)^k := by
  obtain ⟨C,h⟩ := local_valuations (fun i ↦ (H.degree i).ne') H.separable
  exact ⟨C,Nat.cast_nonneg _,fun s _ _ hp hk ↦ (upperMass_card _ _ _ _).trans_le
    (h hp hk s).2⟩

end
end
end PolynomialVisits.Valuations
