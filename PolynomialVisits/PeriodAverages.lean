module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent local factors and exact periods -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {q d e N : ℕ} {f g : ℕ → ℝ} {S : Finset ℕ}

structure Period (q : ℕ) (f : ℕ → ℝ) : Prop where
  pos : 0 < q
  nonneg : ∀ a, 0 ≤ f a
  eq : ∀ a b, a ≡ b [MOD q] → f a = f b

def density (q : ℕ) (f : ℕ → ℝ) := (∑ z ∈ range q, f z) / q

theorem Period.mass (h : Period q f) :
    (∑ z ∈ range q, f z) = q * density q f := by
  rw [density,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.pos.ne')]

theorem Period.density_nonneg (h : Period q f) : 0 ≤ density q f :=
  div_nonneg (sum_nonneg fun z _ ↦ h.nonneg z) (Nat.cast_nonneg _)

theorem Period.one : Period 1 (fun _ ↦ 1) := ⟨one_pos,fun _ ↦ zero_le_one,fun _ _ _ ↦ rfl⟩

theorem Period.mul (h : Period d f) (j : Period e g) :
    Period (d*e) (fun a ↦ f a * g a) := by
  refine ⟨Nat.mul_pos h.pos j.pos,fun a ↦ mul_nonneg (h.nonneg a) (j.nonneg a),?_⟩
  intro a b he
  rw [h.eq a b (he.of_dvd (dvd_mul_right _ _)),j.eq a b (he.of_dvd (dvd_mul_left _ _))]

theorem Period.crt (h : Period d f) (j : Period e g) (hc : Nat.Coprime d e) :
    density (d*e) (fun a ↦ f a * g a) = density d f * density e g := by
  have he : ∑ a ∈ range (d*e), f a * g a =
      ∑ z ∈ range d ×ˢ range e, f z.1 * g z.2 := by
    refine sum_bij (fun a _ ↦ (a%d,a%e)) ?_ ?_ ?_ ?_
    · intro a _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ h.pos),
        mem_range.mpr (Nat.mod_lt _ j.pos)⟩
    · intro a ha b hb he
      exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩).eq_of_lt_of_lt
        (mem_range.mp ha) (mem_range.mp hb)
    · rintro ⟨a,b⟩ hz
      obtain ⟨ha,hb⟩ := mem_product.mp hz
      obtain ⟨hu,hv⟩ := (Nat.chineseRemainder hc a b).property
      refine ⟨_,mem_range.mpr (Nat.chineseRemainder_lt_mul hc a b h.pos.ne' j.pos.ne'),
        Prod.ext ?_ ?_⟩
      · exact Eq.trans hu (Nat.mod_eq_of_lt (mem_range.mp ha))
      · exact Eq.trans hv (Nat.mod_eq_of_lt (mem_range.mp hb))
    · exact fun a _ ↦ congrArg₂ (· * ·) (h.eq _ _ (Nat.mod_mod a _).symm)
        (j.eq _ _ (Nat.mod_mod a _).symm)
  simp only [density,he,sum_product,Nat.cast_mul]
  rw [div_mul_div_comm,sum_mul]
  simp_rw [mul_sum]

theorem Period.product {α : Type*} {S : Finset α} {d : α → ℕ} {u : α → ℕ → ℝ}
    (h : ∀ a ∈ S, Period (d a) (u a))
    (hc : (↑S : Set α).Pairwise (fun i j ↦ Nat.Coprime (d i) (d j))) :
    Period (∏ i ∈ S, d i) (fun z ↦ ∏ i ∈ S, u i z) ∧
    density (∏ i ∈ S, d i) (fun z ↦ ∏ i ∈ S, u i z) =
      ∏ i ∈ S, density (d i) (u i) := by
  induction S using Finset.induction_on with
  | empty => simp [Period.one,density]
  | @insert i S hi ih =>
    have hi' := h i (mem_insert_self _ _)
    have h₀ : S ⊆ insert i S := subset_insert i _
    obtain ⟨h₁,h₂⟩ := ih (fun a ha ↦ h a (h₀ ha)) (hc.mono h₀)
    have ht : Nat.Coprime (d i) (∏ j ∈ S, d j) := by
      exact Nat.coprime_prod_right_iff.mpr fun j hj ↦
        hc (mem_insert_self _ _) (h₀ hj) (fun he ↦ hi (he ▸ hj))
    simp only [prod_insert hi]
    exact ⟨hi'.mul h₁,(hi'.crt h₁ ht).trans (congrArg (_ * ·) h₂)⟩

end
end
end PolynomialVisits.Relative
