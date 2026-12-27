module

public import PolynomialVisits.TightFamilies
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Point-separating exponentials on the one-point compactification -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory OnePoint
open scoped OnePoint Topology
variable {X : Type*} [TopologicalSpace X] {A : Set (X → ℝ)} {g h : X → ℝ}

/-- Tests include a proper cost and separate points. -/
structure Determines (A : Set (X → ℝ)) (g : X → ℝ) : Prop where
  continuous : ∀ h ∈ A, Continuous h
  nonneg : ∀ h ∈ A, ∀ x, 0 ≤ h x
  add : ∀ h ∈ A, ∀ k ∈ A, (fun x ↦ h x + k x) ∈ A
  separates : ∀ x y, x ≠ y → ∃ h ∈ A, h x ≠ h y
  cost : g ∈ A
  sublevel : ∀ a : ℝ, 0 ≤ a → IsCompact {x | g x ≤ a}

variable (ha : Determines A g)

include ha in
theorem Determines.proper : Tendsto g (coclosedCompact X) atTop := by
  refine tendsto_atTop.2 fun a ↦ ?_
  have hk := ha.sublevel (max a 0) (le_max_right ..)
  have hc := isClosed_le (ha.continuous _ ha.cost) (continuous_const (y := max a 0))
  filter_upwards [hk.compl_mem_coclosedCompact_of_isClosed hc] with x hx
  exact (le_max_left a 0).trans (lt_of_not_ge (show ¬g x ≤ max a 0 from hx)).le

def lights (ha : Determines A g) : Submonoid C(OnePoint X,ℝ) where
  carrier := {f | f = 1 ∨ ∃ h ∈ A, ∀ x : X, f x = exp (-h x)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro f k hf hk
    rcases hf with rfl | ⟨h,hh,he⟩
    · simpa using hk
    rcases hk with rfl | ⟨u,hu,hu'⟩
    · rw [mul_one]; exact Or.inr ⟨h,hh,he⟩
    right
    refine ⟨fun x ↦ h x + u x,?_,fun x ↦ ?_⟩
    · exact ha.add _ hh _ hu
    · rw [mul_apply,he,hu',neg_add,exp_add]

def lamp (h : X → ℝ) (hc : Continuous h) (ht : Tendsto h (coclosedCompact X) atTop) :
    C(OnePoint X,ℝ) :=
  OnePoint.continuousMapMk ⟨fun x ↦ exp (-h x),hc.neg.rexp⟩ 0
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))

@[simp] theorem lamp_apply (hc : Continuous h) (ht : Tendsto h (coclosedCompact X) atTop)
    (x : X) : lamp h hc ht x = exp (-h x) := rfl

@[simp] theorem lamp_at_infty (hc : Continuous h) (ht : Tendsto h (coclosedCompact X) atTop) :
    lamp h hc ht ∞ = 0 := rfl

include ha in
theorem Determines.separate_finite (x y : X) (hxy : x ≠ y) :
    ∃ h ∈ A, Tendsto h (coclosedCompact X) atTop ∧ h x ≠ h y := by
  by_cases he : g x = g y
  · obtain ⟨u,hu,hh⟩ := ha.separates x y hxy
    refine ⟨_,ha.add _ ha.cost _ hu,tendsto_atTop_mono
      (fun z ↦ le_add_of_nonneg_right (ha.nonneg _ hu z)) ha.proper,?_⟩
    simpa only [he,ne_eq,add_right_inj] using hh
  · exact ⟨g,ha.cost,ha.proper,he⟩

include ha in
theorem Determines.test_separates :
    (Algebra.adjoin ℝ (lights ha : Set C(OnePoint X,ℝ))).SeparatesPoints := by
  have he (h : X → ℝ) (hm : h ∈ A) (ht : Tendsto h (coclosedCompact X) atTop) :
      lamp h (ha.continuous _ hm) ht ∈ Algebra.adjoin ℝ (lights ha : Set C(OnePoint X,ℝ)) :=
    Algebra.subset_adjoin (show lamp h (ha.continuous _ hm) ht ∈ lights ha from
      Or.inr ⟨_,hm,fun _ ↦ rfl⟩)
  intro x y hxy
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · exact (hxy rfl).elim
  · exact ⟨_,⟨_,he g ha.cost ha.proper,rfl⟩,(exp_pos _).ne⟩
  · exact ⟨_,⟨_,he g ha.cost ha.proper,rfl⟩,(exp_pos _).ne'⟩
  · rename_i x y
    obtain ⟨u,hu,ht,hn⟩ := ha.separate_finite x y (fun h ↦ hxy (congrArg (fun w : X ↦ (w : OnePoint X)) h))
    refine ⟨_,⟨_,he u hu ht,rfl⟩,?_⟩
    exact fun h ↦ hn (neg_injective (exp_injective h))

end Occupation

end
end
end PolynomialVisits
