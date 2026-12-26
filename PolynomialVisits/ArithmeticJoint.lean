module

public import PolynomialVisits.ArithmeticProcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Assembling the arithmetic inputs to the weighted estimates -/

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

include H in
theorem Prescription.construct (B : ℝ) :
    ∃ R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B),
      Nonempty (WithCounts R) := by
  obtain ⟨R⟩ := H.matched (fun p (h : p ∈ observed L M B) ↦ (mem_observed.mp h).1)
  exact ⟨R,R.with_counts H.scale.roots⟩

include H hv hm hz hd ha hr Hf hα hα' hn in
/-- All hypotheses of §7 except for estimates on the actual count distribution.
The constants are independent of every admissible shift, prescription and grid. -/
theorem Prescription.joint (m : ι → Bool) (hs : 16 ≤ a₀)
    (ht : 2 * (F + slopeCeiling P) ≤ a₀) (hh : 1 + 3 * (F + slopeCeiling P) ≤ h₀)
    (hj : S ⊆ Icc a₀ n₀) (hw : ∀ j ∈ S, relevant d A L (j+α)) :
    Joint G₀.measure (ratesAt P (exp L) B α) (ticks L α)
      (shift P s L M m) (shiftedZ P s L α m) a₀ n₀ h₀ S (1/8)
      (slopeCeiling P + (F + slopeCeiling P)) (momentCost ι C σ B) (shiftCost ι C σ B A) := by
  have he : 1 < exp L := one_lt_exp_iff.mpr (by linarith [H.scale.length])
  have hl : 1 ≤ a₀ := by omega
  have ho := H.observations G₀ hz Hf hα hα' hn hl (Subset.refl (Icc a₀ n₀))
  have hy (j : ℕ) (hj : j ∈ Icc a₀ n₀) : 16 ≤ (j:ℝ) := by
    exact_mod_cast hs.trans (mem_Icc.mp hj).1
  refine ⟨ho.model,Hf.stride he hα hα' (hz.trans (cutAt_anti he hn)) hl ht hh,
    hj,by norm_num,?_,?_,by linarith [Hf.pos,one_le_ceiling P],?_,
    fun _ _ _ ↦ Measurable.of_discrete,fun _ _ ↦ Measurable.of_discrete,
    momentCost_nonneg ..,H.shift_moment G₀ hv Hf.base hm hz m,
    Measurable.of_discrete,H.matched_sum G₀ hv Hf.base hm hz hd ha hr hα m ?_⟩
  · intro j h i
    have hg := (ho.linear j h).lower (ht.trans (Nat.cast_le.mpr (mem_Icc.mp h).1)) i
    linarith
  · intro j h
    linarith [hy j (hj h)]
  · intro j h i
    exact (ho.linear j (hj h)).upper i
  · intro j h
    exact ⟨by linarith [hy j (hj h)],
      (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hj h)).2) _).trans hn, hw j h⟩

end
end
end PolynomialVisits.Valuations
