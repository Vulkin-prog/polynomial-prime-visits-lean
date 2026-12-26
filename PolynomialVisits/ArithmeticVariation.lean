module

public import PolynomialVisits.ShortEnd
public import PolynomialVisits.ArithmeticLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full weighted variation estimate for a conditioned integer -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {R : Matched P s E W} {G : WithCounts R}
variable {m : ι → Bool} {z : Space ι W}

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
  {R₀ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₀ : WithCounts R₀)
  (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
  (hb : 1 ≤ B) (hm : 32 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M)

variable {A α : ℝ} (hd : Carrier P s d) (ha : 0 ≤ A) (hr : log d ≤ A * L)

open MeasureTheory ProbabilityTheory

variable {F : ℝ} {a₀ n₀ h₀ : ℕ} (Hf : RateError P B F)
  (hα : 0 ≤ α) (hα' : α ≤ 1) (hn : (n₀:ℝ) + α ≤ M) (ha₀ : 1 ≤ a₀)

def variationCost (P : ι → ℤ[X]) (C σ B F A : ℝ) (a₀ h₀ : ℕ) :=
  variationPrice (Fintype.card ι) h₀ (1/8) (slopeCeiling P + (F + slopeCeiling P))
    (momentCost ι C σ B) (shiftCost ι C σ B A) (F + slopeCeiling P) (a₀ + 11)

theorem targetRate_close {t : ι → ℝ≥0} {j : ℕ}
    (ht : LinearRange (multiplicity P) t j (slopeCeiling P) F) (i : ι) :
    |(t i:ℝ) - targetRate P j i| ≤ F := by
  simpa [targetRate,multiplicity] using ht.close i

include H hv hm hz hd ha hr Hf hα hα' hn in
theorem Prescription.weightedtv_aux (m : ι → Bool) (hs : 16 ≤ a₀)
    (ht : 2 * (F + slopeCeiling P) ≤ a₀) (hh : 1 + 3 * (F + slopeCeiling P) ≤ h₀)
    (hj : S ⊆ Icc 1 n₀) (f : ℕ → ℂ) (hf : ∀ x ∈ conditioned P s N (frozen L M) v, ‖f x‖ ≤ 1) :
    ∑ j ∈ S, variationNorm
      (weightedError P s (conditioned P s N (frozen L M) v) L B α m f j)^2 / (j:ℝ) ≤
      variationCost P C σ B F A a₀ h₀ := by
  have hl : 0 < L := by linarith [H.scale.length]
  obtain ⟨R,⟨G⟩⟩ := H.construct B
  let J := core S a₀ d A L α
  have hJ : J ⊆ S := core_subset
  have hg := H.joint G hv hm hz hd ha hr Hf hα hα' hn m hs ht hh
    (core_range (a := a₀) (d := d) (A := A) (L := L) (α := α) hj)
    (fun _ h ↦ (mem_filter.mp h).2.2)
  have he : ∑ j ∈ S \ J, 1/(j:ℝ) ≤ a₀ + (11:ℝ) := by
    simpa [atomScale,sq_sqrt,J] using bad_scales (d := d) (a := a₀) (A := A) hl
      H.scale.log_length hz hj hn hα hα' (by norm_num : 0 < 2)
  have ho := H.observations G hz Hf hα hα' hn le_rfl hj
  have hw := hg.weighted_tv (m := targetRate P) (G.test f hf) hJ
    (fun _ _ ↦ Measurable.of_discrete) he
    (fun j h ↦ targetRate_close (ho.linear j (hJ h)))
  refine le_trans (sum_le_sum fun j h ↦ ?_) hw
  have hl' : (j:ℝ) + α ≤ M := (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hj h)).2) _).trans hn
  rw [G.weighted_eq hl hl' m f]

end
end
end PolynomialVisits.Valuations
