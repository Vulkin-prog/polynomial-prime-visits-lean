module

public import PolynomialVisits.ImageCoordinates
public import PolynomialVisits.Resample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eliminating one independent block of an arbitrary lattice projection -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

universe u v w z

variable {I : Type z} [Fintype I] [DecidableEq I] {Ω : I → Type w}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

variable {V : Type v} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {J : I → Type u} [∀ i, Fintype (J i)]
  {S : Finset I} {f : ∀ i, (J i → ℤ) →+ V} {i : I} {t : ℝ} {a : I → ℝ}
  {X : ∀ i, Ω i → J i → ℤ} {E : ∀ i, Set (Ω i)}
open Module Submodule

structure Row (ι : Type*) where
  d : ℕ
  map : (ι → ℤ) →+ (Fin d → ℤ)
  onto : Function.Surjective map

variable {row : ∀ i, Row (J i)}

def atLevel (S : Finset I) (f : ∀ i, (J i → ℤ) →+ V)
    (X : ∀ i, Ω i → J i → ℤ) (E : ∀ i, Set (Ω i)) (y : V) :=
  {z : ∀ i, Ω i | (∀ i ∈ S, z i ∈ E i) ∧ ∑ i ∈ S, f i (X i (z i)) = y}

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℚ V] in
theorem image_row (f : (J i → ℤ) →+ V) :
    ∃ r : Row (J i), finrank ℚ (imageSpace f) ≤ r.d ∧
      ∀ x y, f x = f y → r.map x = r.map y := by
  obtain ⟨d,g,ho,hr,he⟩ := image_coordinates f
  exact ⟨⟨d,g,ho⟩,hr,he⟩

omit [Fintype I] [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  [FiniteDimensional ℚ V] [∀ i, Fintype (J i)] in
theorem level_after_update (hi : i ∉ S) {x : ∀ j, Ω j} {y : V} {b : Ω i}
    (h : Function.update x i b ∈ atLevel (insert i S) f X E y) :
    b ∈ E i ∧ f i (X i b) + ∑ j ∈ S, f j (X j (x j)) = y ∧
      x ∈ atLevel S (remaining f i) X E ((imageSpace (f i)).mkQ y) := by
  have hw : f i (X i b) + ∑ j ∈ S, f j (X j (x j)) = y := by
    refine Eq.trans ?_ h.2
    rw [sum_insert hi,Function.update_self]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)])
  refine ⟨by simpa using h.1 i (mem_insert_self ..),hw,fun j hj ↦ ?_,?_⟩
  · have hh := h.1 j (mem_insert_of_mem hj)
    rwa [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)] at hh
  rw [←hw,map_add,map_sum,
    show (imageSpace (f i)).mkQ (f i (X i b)) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr (image_mem (f i) _), zero_add]
  rfl

omit [FiniteDimensional ℚ V] [∀ i, Fintype (J i)] in
theorem block_condition (hi : i ∉ S) {r : Row (J i)} {c : ℝ} (hc : 0 ≤ c)
    (ht : 1 ≤ t) (hd : finrank ℚ (imageSpace (f i)) ≤ r.d)
    (he : ∀ x y, f i x = f i y → r.map x = r.map y)
    (hp : ∀ k, t^r.d * (μ i).real {b | b ∈ E i ∧ r.map (X i b) = k} ≤ c)
    (y : V) :
    t^finrank ℚ (imageSpace (f i)) * (Measure.pi μ).real (atLevel (insert i S) f X E y) ≤
      c * (Measure.pi μ).real (atLevel S (remaining f i) X E ((imageSpace (f i)).mkQ y)) := by
  refine resample_bound (i := i) ?_
  intro x
  let A := {b | Function.update x i b ∈ atLevel (insert i S) f X E y}
  by_cases hh : A.Nonempty
  · obtain ⟨b,hb⟩ := hh
    obtain ⟨_,hb',hx⟩ := level_after_update hi hb
    rw [Set.indicator_of_mem hx]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ ht hd) (measureReal_mono ?_)
      measureReal_nonneg (by positivity)) (hp (r.map (X i b)))
    intro a ha
    obtain ⟨ha',ha'',_⟩ := level_after_update hi ha
    exact ⟨ha',he _ _ (add_right_cancel (ha''.trans hb'.symm))⟩
  change _ * (μ i).real A ≤ _
  rw [Set.not_nonempty_iff_eq_empty.mp hh,measureReal_empty,mul_zero]
  exact Set.indicator_nonneg (fun _ _ ↦ hc) _

end
end
end PolynomialVisits
