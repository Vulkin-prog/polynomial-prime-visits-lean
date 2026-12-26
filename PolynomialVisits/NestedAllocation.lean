module

public import PolynomialVisits.Saturation
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous saturation for a finite nested chain of countable partitions -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

variable {ι : Type*} [LinearOrder ι] {κ : ι → Type*}
  {X : ∀ i, α → κ i} {Y : ∀ i, β → κ i}

def Nested (X : ∀ i, α → κ i) (Y : ∀ i, β → κ i) :=
  ∀ i j, i ≤ j → ∀ a b, X j a = Y j b → X i a = Y i b

theorem Nested.allocate (hn : Nested X Y) (hμ : Weight μ) (hν : Weight ν)
    (S : Finset ι) :
    ∃ R : Allocation μ ν, (∀ i ∈ S, R.Saturated (X i) (Y i)) ∧
      ∀ j, (∀ i ∈ S, j < i) → R.Same (X j) (Y j) := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨start hμ hν,by simp,fun _ _ _ _ _ ↦ rfl⟩
  | insert j S hj ih =>
    obtain ⟨R,hs,hr⟩ := ih
    refine ⟨R.fill (X j) (Y j),?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact (hr i hj).saturate
      exact (hs i h).persist _ _
    · intro i hi
      exact (hr j hj).fill.coarser (hn i j (hi _ (mem_insert_self _ _)).le)

namespace Allocation

variable (R : Allocation μ ν)
theorem summable (hμ : Weight μ) :
    Summable (Function.uncurry R.flow) := by
  apply (summable_prod_of_nonneg (fun z ↦ R.pos z.1 z.2)).mpr
  exact ⟨fun a ↦ (R.row a).summable,(hμ.sum.sub R.lw.sum).congr
    (fun a ↦ (R.row a).tsum_eq.symm)⟩

theorem balance_equal (hμ : Weight μ) (hν : Weight ν)
    (he : (∑' a, μ a) = ∑' b, ν b) :
    (∑' a, R.left a) = ∑' b, R.right b := by
  have hh := Summable.tsum_comm (f := R.flow) (R.summable hμ)
  have hc : ∀ b, (∑' a, R.flow a b) = ν b - R.right b := fun b ↦ (R.col b).tsum_eq
  have hr : ∀ a, (∑' b, R.flow a b) = μ a - R.left a := fun a ↦ (R.row a).tsum_eq
  simp_rw [hc,hr] at hh
  rw [hν.sum.tsum_sub R.rw.sum,hμ.sum.tsum_sub R.lw.sum,he] at hh
  linarith only [hh]

def Complete := (∀ a, R.left a = 0) ∧ ∀ b, R.right b = 0

def finish := R.fill (fun _ ↦ ()) (fun _ ↦ ())

theorem complete_finish (hμ : Weight μ) (hν : Weight ν)
    (he : (∑' a, μ a) = ∑' b, ν b) : R.finish.Complete := by
  have ht : total R.left (fun _ ↦ ()) () = total R.right (fun _ ↦ ()) () := by
    simpa [total,block] using R.balance_equal hμ hν he
  constructor
  · intro a
    change balance R.left R.right (fun _ ↦ ()) (fun _ ↦ ()) a = 0
    rw [balance,spent R.lw R.rw a ht.le,sub_self]
  intro b
  change balance R.right R.left (fun _ ↦ ()) (fun _ ↦ ()) b = 0
  rw [balance,spent R.rw R.lw b ht.ge,sub_self]

end Allocation

theorem Nested.matching (hn : Nested X Y) (hμ : Weight μ) (hν : Weight ν)
    (he : (∑' a, μ a) = ∑' b, ν b) (S : Finset ι) :
    ∃ R : Allocation μ ν, R.Complete ∧ ∀ i ∈ S, R.Saturated (X i) (Y i) := by
  obtain ⟨R,hs,_⟩ := hn.allocate hμ hν S
  exact ⟨R.finish,R.complete_finish hμ hν he,fun i hi ↦ (hs i hi).persist _ _⟩

end
end
end PolynomialVisits.Matching
