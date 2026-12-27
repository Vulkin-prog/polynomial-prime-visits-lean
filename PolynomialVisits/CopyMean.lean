module

public import PolynomialVisits.SameValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two independent integers in the original dyadic interval -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

def pairs (E : Finset ℕ) := Fintype.piFinset (fun _ : Bool ↦ E)

def twinMean (E : Finset ℕ) (g : ℕ → ℕ → ℂ) :=
  complexMean E (fun n ↦ complexMean E (g n))

def atPair (x : ℝ) (g : ℕ → ℕ → ℂ) (z : Bool → ℕ) :=
  g (origin x (z false)) (origin x (z true))

theorem pairs_mean (E : Finset ℕ) (g : ℕ → ℕ → ℂ) :
    sampleMean (pairs E) (fun z ↦ g (z false) (z true)) = twinMean E g := by
  have he : ∑ z ∈ pairs E, g (z false) (z true) =
      ∑ y ∈ E ×ˢ E, g y.1 y.2 := by
    refine sum_bij' (fun z _ ↦ (z false,z true))
      (fun y _ i ↦ if i then y.2 else y.1) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      exact mem_product.mpr ⟨Fintype.mem_piFinset.mp hz _,Fintype.mem_piFinset.mp hz _⟩
    · intro y hy
      obtain ⟨ha,hb⟩ := mem_product.mp hy
      exact Fintype.mem_piFinset.mpr fun i ↦ by cases i <;> simp [ha,hb]
    · intro z _;funext i;cases i <;> rfl
    · intro z _;rfl
    exact fun z _ ↦ rfl
  rw [sampleMean,he,sum_product,twinMean,complexMean]
  simp only [complexMean,pairs,Fintype.card_piFinset,Fintype.prod_bool,Nat.cast_mul,←sum_div]
  ring

theorem twin_reindex (x : ℝ) (g : ℕ → ℕ → ℂ) :
    sampleMean (pairs (range (dyad x).card)) (atPair x g) =
      twinMean (dyad x) g := by
  unfold atPair
  rw [pairs_mean _ (fun n m ↦ g (origin x n) (origin x m))]
  unfold twinMean
  have hh (n) : complexMean (range (dyad x).card) (fun m ↦ g (origin x n) (origin x m)) =
      complexMean (dyad x) (g (origin x n)) := reindex x _
  simp only [hh]
  exact reindex x (fun n ↦ complexMean (dyad x) (g n))

theorem twin_product (x : ℝ) (W : ℕ → ℂ) :
    sampleMean (pairs (range (dyad x).card)) (atPair x (fun n m ↦ W n * W m)) =
      complexMean (dyad x) W ^ 2 := by
  rw [twin_reindex,twinMean]
  simp only [complexMean,←mul_sum,mul_div_assoc,←sum_mul]
  ring

end Signs

end
end
end PolynomialVisits
