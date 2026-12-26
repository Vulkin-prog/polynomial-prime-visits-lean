module

public import PolynomialVisits.DiscriminantBound
import Mathlib.Algebra.Field.ZMod

/-! # Prime roots and translated prime-power conditions -/

namespace PolynomialVisits
open Polynomial Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {P : ℤ[X]} {D p k : ℕ} {a b : ℤ}
variable {s : ℤ} {x y : ℕ}

def residueRoots (P : ℤ[X]) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun a ↦ (P.map (Int.castRingHom (ZMod p))).eval a = 0

def rho (P : ℤ[X]) (p : ℕ) : ℕ :=
  if h : p = 0 then 0 else
    letI : NeZero p := ⟨h⟩
    (residueRoots P p).card

def congruenceRoots (P : ℤ[X]) (s : ℤ) (q : ℕ) : Finset ℕ :=
  (range q).filter fun x ↦ (q:ℤ) ∣ P.eval ((x:ℤ)+s)

theorem rho_eq (P : ℤ[X]) (p : ℕ) [NeZero p] : rho P p = (residueRoots P p).card := by
  simp [rho, NeZero.ne p]

theorem mem_residueRoots [NeZero p] : (a : ZMod p) ∈ residueRoots P p ↔ (p:ℤ) ∣ P.eval a := by
  rw [residueRoots,mem_filter, and_iff_right (mem_univ _), eval_map,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (congrArg (· = 0) (eval₂_at_apply (p := P) (Int.castRingHom (ZMod p)) a)).to_iff

theorem mem_congruenceRoots :
    x ∈ congruenceRoots P s p ↔ x < p ∧ (p:ℤ) ∣ P.eval ((x:ℤ)+s) := by
  simp [congruenceRoots]

theorem congruenceRoots_card (P : ℤ[X]) (s : ℤ) (p : ℕ) [NeZero p] :
    (congruenceRoots P s p).card = rho P p := by
  rw [rho_eq]
  refine card_bij (fun x _ ↦ (((x:ℤ)+s:ℤ) : ZMod p)) (fun x hx ↦
    mem_residueRoots.mpr (mem_congruenceRoots.mp hx).2) ?_ ?_
  · intro x hx y hy he
    push_cast at he
    have hc := (ZMod.natCast_eq_natCast_iff x y p).mp (add_right_cancel he)
    exact hc.eq_of_lt_of_lt (mem_congruenceRoots.mp hx).1 (mem_congruenceRoots.mp hy).1
  · intro y hy
    refine ⟨(y-s).val, mem_congruenceRoots.mpr ⟨ZMod.val_lt _, ?_⟩, ?_⟩
    · rw [← mem_residueRoots]
      simpa using hy
    · simp

theorem Certificate.rho_le (H : Certificate P D) [Fact p.Prime] :
    rho P p ≤ max P.natDegree D := by
  rw [rho_eq]
  by_cases hd : p ≤ D
  · have hb := card_le_univ (residueRoots P p)
    rw [ZMod.card] at hb
    exact hb.trans (le_max_of_le_right hd)
  let f := Int.castRingHom (ZMod p)
  have hn : P.map f ≠ 0 := by
    intro he
    obtain ⟨U,V,h⟩ := H.bezout
    have h₀ := congrArg (Polynomial.map f) h
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      ← derivative_map, he, derivative_zero, zero_mul, zero_mul, add_zero, map_C] at h₀
    have h₁ := C_injective (h₀.symm.trans (map_zero _).symm)
    have h₂ : (D : ZMod p) = 0 := by simpa [f] using h₁
    exact hd (Nat.le_of_dvd H.pos ((ZMod.natCast_eq_zero_iff D p).mp h₂))
  refine le_max_of_le_left (le_trans ?_ (natDegree_map_le (p := P) (f := f)))
  refine le_trans (b := (P.map f).roots.toFinset.card)
    (card_le_card fun x hx ↦ Multiset.mem_toFinset.mpr ((mem_roots hn).mpr
      (mem_filter.mp hx).2)) ?_
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

end
end
end PolynomialVisits
