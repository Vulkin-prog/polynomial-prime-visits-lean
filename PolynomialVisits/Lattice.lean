module

public import PolynomialVisits.UnitDifference

/-! # A common lattice displacement on a family of cells -/

namespace PolynomialVisits
open Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {ι κ : Type*} {t : ι → ℝ≥0} {T : Finset κ} {x y : κ → ι → ℕ} {w : ι → ℤ}

def displacement (T : Finset κ) (x y : κ → ι → ℕ) (w : ι → ℤ) : Prop :=
  ∀ u ∈ T, ∀ a, (x u a : ℤ) + w a = y u a

theorem displacement.inj (h : displacement T x y w) (hx : Set.InjOn x ↑T) : Set.InjOn y ↑T := by
  intro u hu v hv he
  refine hx hu hv (funext fun a ↦ ?_)
  have h1 := h u hu a
  have h2 := h v hv a
  rw [he] at h1
  omega

variable [Fintype ι]

def length₁ (w : ι → ℤ) : ℕ := ∑ a, (w a).natAbs

@[simp] theorem length₁_neg (w : ι → ℤ) : length₁ (-w) = length₁ w := by
  simp [length₁]

theorem length₁_zero (hw : length₁ w = 0) : w = 0 := by
  funext a
  have ha := single_le_sum (f := fun b ↦ (w b).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
  unfold length₁ at hw
  change w a = 0
  omega

variable [DecidableEq ι]

/-- At each step all cells move in the same direction. Intermediate
counts stay between the endpoints coordinate by coordinate. -/
theorem displacement.step (hd : displacement T x y w) (hw : w ≠ 0)
    (hx : ∀ u ∈ T, InBand t (x u)) (hy : ∀ u ∈ T, InBand t (y u)) :
    ∃ (a : ι) (z : κ → ι → ℕ) (w' : ι → ℤ), length₁ w' + 1 = length₁ w ∧
      displacement T z y w' ∧ (∀ u ∈ T, InBand t (z u)) ∧
      ((∀ u ∈ T, z u = bump a (x u)) ∨ (∀ u ∈ T, x u = bump a (z u))) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hw
  change w a ≠ 0 at ha
  let d : ℤ := if 0 < w a then 1 else -1
  let z (u : κ) := Function.update (x u) a ((x u a : ℤ) + d).toNat
  let w' := Function.update w a (w a - d)
  have hz (u : κ) (hu : u ∈ T) : (z u a : ℤ) = x u a + d := by
    have hh := hd u hu a
    simp only [z, Function.update_self, d]
    split <;> omega
  have hb (u : κ) (b : ι) (h : b ≠ a) : z u b = x u b := Function.update_of_ne h _ _
  refine ⟨a, z, w', ?_, ?_, ?_, ?_⟩
  · have hc : (w' a).natAbs + 1 = (w a).natAbs := by
      simp only [w', Function.update_self, d]
      split <;> omega
    have he : (∑ b ∈ univ.erase a, (w' b).natAbs) = ∑ b ∈ univ.erase a, (w b).natAbs := by
      refine sum_congr rfl fun b hb' ↦ ?_
      unfold w'
      rw [Function.update_of_ne (mem_erase.mp hb').1]
    unfold length₁
    rw [← sum_erase_add _ (fun b ↦ (w' b).natAbs) (mem_univ a),
      ← sum_erase_add _ (fun b ↦ (w b).natAbs) (mem_univ a), he, add_assoc, hc]
  · intro u hu b
    have hh := hd u hu b
    by_cases h : b = a
    · subst b
      rw [hz u hu, show w' a = _ from Function.update_self _ _ _]
      omega
    · rw [hb u b h, show w' b = w b from Function.update_of_ne h _ _, hh]
  · intro u hu b
    by_cases he : b = a
    · subst b
      have hh := hd u hu a
      have hz' := hz u hu
      have hr : (x u a ≤ z u a ∧ z u a ≤ y u a) ∨ (y u a ≤ z u a ∧ z u a ≤ x u a) := by
        unfold d at hz'
        split at hz' <;> omega
      have hb' (v l : ι → ℕ) (hv : InBand t v) (hl : InBand t l)
          (hvz : v a ≤ z u a) (hzl : z u a ≤ l a) :
          (t a : ℝ) ≤ 2 * z u a ∧ (z u a : ℝ) ≤ 2 * t a :=
        ⟨(hv a).1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hvz) (by norm_num)),
          (Nat.cast_le.mpr hzl).trans (hl a).2⟩
      rcases hr with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact hb' _ _ (hx u hu) (hy u hu) h1 h2
      · exact hb' _ _ (hy u hu) (hx u hu) h1 h2
    · rw [hb u b he]
      exact hx u hu b
  · by_cases hp : 0 < w a
    · left
      intro u hu
      funext b
      by_cases h : b = a
      · subst b
        rw [bump_same]
        have h1 := hz u hu
        simp only [d, hp, ite_true] at h1
        omega
      · rw [bump_other h, hb u b h]
    · right
      intro u hu
      funext b
      by_cases h : b = a
      · subst b
        rw [bump_same]
        have h1 := hz u hu
        simp only [d, ite_eq_right hp] at h1
        omega
      · rw [bump_other h, hb u b h]

end
end
end PolynomialVisits
