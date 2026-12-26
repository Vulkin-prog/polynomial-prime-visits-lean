module

public import PolynomialVisits.DisjointIncrements
public import PolynomialVisits.DisplacementSum
public import PolynomialVisits.Observations
public import PolynomialVisits.WeightedProjection
public import PolynomialVisits.ArithmeticRates
import Mathlib.Tactic.Linarith

/-! # Independent increments and arithmetic means on translated grids -/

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

include H hn in
theorem Prescription.counts (a₀ : ℕ) :
    Counts G₀.measure (ratesAt P (exp L) B α) (ticks L α) a₀ n₀ := by
  have hl : 0 < L := by linarith [H.scale.length]
  have hw := G₀.counts H.scale.roots hl α a₀ n₀
  refine ⟨?_,hw.inc,hw.coords⟩
  intro i j hj
  have he : (j:ℝ) + α ≤ M :=
    (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp hj).2) _).trans hn
  rw [ratesAt, ← tickRate_eq (B := B) P hl he i]
  exact hw.law _ _ hj

include H hn hα hα' ha₀ hz Hf in
theorem Prescription.observations {J : Finset ℕ} (hj : J ⊆ Icc a₀ n₀) :
    Observations G₀.measure (ratesAt P (exp L) B α) (ticks L α) a₀ n₀
      J (multiplicity P) (slopeCeiling P) (F + slopeCeiling P) := by
  have he : 1 < exp L := one_lt_exp_iff.mpr (by linarith [H.scale.length])
  refine ⟨H.counts G₀ hn a₀,hj,fun _ _ _ ↦ Measurable.of_discrete,?_⟩
  intro j hj'
  have hj₀ := mem_Icc.mp (hj hj')
  exact Hf.on_grid he hα hα' (ha₀.trans hj₀.1)
    (hz.trans (cutAt_anti he ((add_le_add_left (Nat.cast_le.mpr hj₀.2) _).trans hn)))

def shiftedZ {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (L α : ℝ) (m : ι → Bool)
    (j : ℕ) (z : Space ι W) := actual P s L (j+α) m z

def momentCost (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  shiftConstant (tailFactor ι C σ B) (tailRate ι σ B / ((Fintype.card ι:ℝ)+1)^2) (Fintype.card ι)

theorem momentCost_nonneg (ι : Type*) [Fintype ι] (C σ B : ℝ) :
    0 ≤ momentCost ι C σ B := by
  have hh : 0 ≤ tailFactor ι C σ B := by linarith [tailFactor_ge ι C σ B]
  exact mul_nonneg (mul_nonneg hh (exp_pos _).le) (pow_nonneg geometricMass_nonneg _)

include H hv hb hm hz in
theorem Prescription.shift_moment (m : ι → Bool) :
    ShiftMoment G₀.measure (shift P s L M m) (momentCost ι C σ B) := by
  have hh : 0 ≤ tailFactor ι C σ B := by linarith [tailFactor_ge ι C σ B]
  refine ShiftMoment.of_radius hh (tailRate_pos ι H.scale.positive hb) Measurable.of_discrete
    (fun w ↦ ?_)
  rw [G₀.real_prob,neg_mul,neg_mul]
  exact H.shiftlaw G₀ hv hb hm hz m w

include H hv hb hm hz hd ha hr hα in
theorem Prescription.matched_sum (m : ι → Bool)
    (hS : ∀ j ∈ S, 1 ≤ j + α ∧ (j:ℝ) + α ≤ M ∧ relevant d A L (j+α)) :
    ∑ j ∈ S, √(PolynomialVisits.mismatch G₀.measure (ticks L α) (shift P s L M m) (shiftedZ P s L α m) j) ≤
      shiftCost ι C σ B A := by
  refine le_trans (sum_le_sum fun j _ ↦ sqrt_le_sqrt ?_) (H.shifterr G₀ hv hb hm hz hd ha hr hα hS)
  rw [PolynomialVisits.mismatch,G₀.real_prob]
  exact G₀.weight.mono (fun _ h ↦ ⟨m,h⟩)

end
end
end PolynomialVisits.Valuations
