module

public import PolynomialVisits.SieveBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The support of both approximating products fits the same modulus budget -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {N n r d : ℕ} {S T : Finset ℕ} {H C L c u σ : ℝ} {x : ℕ → ℝ}
  {B R : Fin n → Finset ℕ}

def orderAt {n : ℕ} (r : ℕ) (v : Fin n) := r + v.val

theorem band_budget (n : ℕ) (r : ℕ) :
    ∑ i ∈ range n, (2*((r:ℝ) + i)+1) / 2^i ≤ 4*r+6 := by
  induction n generalizing r with
  | zero => simp; positivity
  | succ n ih =>
    rw [sum_range_succ']
    have h : (∑ i ∈ range n, (2*((r:ℝ)+↑(i+1))+1)/2^(i+1)) =
        (∑ i ∈ range n, (2*((↑(r+1):ℝ)+i)+1)/2^i)/2 := by
      rw [sum_div]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ,Nat.cast_succ,Nat.cast_succ]
      field_simp
      ring
    rw [h]
    have ht := ih (r+1)
    rw [Nat.cast_succ] at ht
    norm_num
    linarith

theorem union_budget (hb : ∀ i, Band (B i) H i)
    (hd : (Set.univ : Set (Fin n)).PairwiseDisjoint B) (hH : 0 ≤ H)
    (hr : R ∈ selections B) (hc : ∀ i, (R i).card ≤ 2*orderAt r i+1) :
    ∑ p ∈ univ.biUnion R, log p ≤ (4*r+6) * H := by
  have hs : R ≤ B := mem_selections.mp hr
  have hd' : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint R := by
    simpa using hd.mono hs
  rw [sum_biUnion hd']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (band_budget n r) hH)
  rw [← Fin.sum_univ_eq_sum_range,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have h₁ := sum_le_sum (s := R i) (f := fun p : ℕ ↦ log p)
    (g := fun _ ↦ H/2^i.val) fun p hp ↦ (hb i p (hs i hp)).2
  rw [sum_const,nsmul_eq_mul] at h₁
  refine h₁.trans ?_
  have he : ((R i).card:ℝ) ≤ 2*((r:ℝ)+i.val)+1 := by
    simpa [orderAt] using (Nat.cast_le (α := ℝ)).mpr (hc i)
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  exact le_of_eq (by ring)

theorem product_budget (hb : ∀ i, Band (B i) H i)
    (hd : (Set.univ : Set (Fin n)).PairwiseDisjoint B) (hH : 0 ≤ H)
    (hp : ∀ p ∈ univ.biUnion B, p.Prime)
    (hr : R ∈ selections B) (hc : ∀ i, (R i).card ≤ 2*orderAt r i+1) :
    (↑(∏ p ∈ univ.biUnion R, p):ℝ) ≤ exp ((4*r+6) * H) := by
  have hn (p : ℕ) (h : p ∈ univ.biUnion R) : 0 < (p:ℝ) := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    exact Nat.cast_pos.mpr (hp p (mem_biUnion.mpr
      ⟨i,hi,mem_selections.mp hr i h⟩)).pos
  rw [Nat.cast_prod,←log_le_iff_le_exp (prod_pos hn),log_prod fun i h ↦ (hn i h).ne']
  exact union_budget hb hd hH hr hc

def initial (c u : ℝ) : ℕ := ⌈c*u⌉₊

theorem order_budget (hu : 0 < u) (hL : 0 ≤ L) (h : 10 ≤ c*u) :
    (4*initial c u + 6) * (L/u) ≤ 5*c*L := by
  have hu₁ : (initial c u:ℝ) < c*u+1 :=
    Nat.ceil_lt_add_one (by linarith)
  rw [←mul_div_assoc,div_le_iff₀ hu]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith :
    4*(initial c u:ℝ)+6 ≤ 5*c*u) hL) (by ring_nf;exact le_rfl)

end
end
end PolynomialVisits.Relative
