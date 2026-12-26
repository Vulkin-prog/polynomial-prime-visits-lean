module

public import PolynomialVisits.PrimeWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Mertens estimate stable under addition and finitely many local changes -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

def primeMass (f : ℕ → ℕ) (y : ℝ) :=
  ∑ p ∈ ⌊y⌋₊.primesLE, (f p:ℝ) * (p:ℝ)⁻¹

def PrimeLaw (f : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 3/2 ≤ y → |primeMass f y - b * log (log y)| ≤ C

variable {f g : ℕ → ℕ} {a b : ℕ}

theorem PrimeLaw.zero : PrimeLaw (fun _ ↦ 0) 0 :=
  ⟨0,fun _ _ ↦ by simp [primeMass]⟩

theorem PrimeLaw.add (hf : PrimeLaw f a) (hg : PrimeLaw g b) :
    PrimeLaw (fun p ↦ f p + g p) (a+b) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,fun y hy ↦ ?_⟩
  have he : primeMass (fun p ↦ f p + g p) y = primeMass f y + primeMass g y := by
    simp [primeMass,add_mul,sum_add_distrib]
  rw [he,Nat.cast_add,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hA y hy) (hB y hy))

theorem PrimeLaw.congr (hf : PrimeLaw f b)
    (he : ∀ᶠ p in atTop, p.Prime → f p = g p) : PrimeLaw g b := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨m,hm⟩ := eventually_atTop.1 he
  let d := fun p : ℕ ↦ (g p:ℝ) * (p:ℝ)⁻¹ - (f p:ℝ) * (p:ℝ)⁻¹
  refine ⟨(∑ p ∈ range m, |d p|) + A,fun y hy ↦ ?_⟩
  have he' : primeMass g y - primeMass f y =
      ∑ p ∈ ⌊y⌋₊.primesLE ∩ range m, d p := by
    rw [primeMass,primeMass,←sum_sub_distrib]
    refine (sum_subset inter_subset_left ?_).symm
    intro p hp hx
    have hh : m ≤ p := le_of_not_gt fun h ↦ hx (mem_inter.mpr ⟨hp,mem_range.mpr h⟩)
    simp [hm p hh (Nat.mem_primesLE.mp hp).2]
  rw [← sub_add_sub_cancel (primeMass g y) (primeMass f y)]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hA y hy))
  rw [he']
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ ↦ abs_nonneg _))

end
end
end PolynomialVisits.IdealSums
