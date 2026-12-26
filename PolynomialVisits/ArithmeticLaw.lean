module

public import PolynomialVisits.ArithmeticJoint
public import PolynomialVisits.WeightedVariation
import Mathlib.Tactic.Ring

/-! # Returning from the joint space to finite arithmetic averages -/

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

open MeasureTheory ProbabilityTheory

def complexMean (E : Finset ℕ) (F : ℕ → ℂ) := (∑ z ∈ E, F z) / E.card

def readCounts {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (W : Finset ℕ) (L t : ℝ)
    (m : ι → Bool) (x : ℕ) := cutSum L t (score m) (listing P s W x)

namespace WithCounts

variable (G : WithCounts R)

theorem sample_ae : ∀ᵐ z ∂G.measure, z.1.1 ∈ E := by
  rw [ae_iff,G.measure_prob,G.first_event (fun z ↦ z.1 ∉ E),
    R.full.left_event (uniform_weight R.positive) (fun x ↦ x ∉ E),prob_zero,ENNReal.ofReal_zero]
  intro z hz
  simp [uniform,flag,hz]

theorem test (F : ℕ → ℂ) (hF : ∀ x ∈ E, ‖F x‖ ≤ 1) :
    UnitTest G.measure (fun z ↦ F z.1.1) :=
  ⟨Measurable.of_discrete.aestronglyMeasurable,G.sample_ae.mono fun z hz ↦ hF z.1.1 hz⟩

theorem mean (F : ℕ → ℂ) :
    (∫ z, F z.1.1 ∂G.measure) = complexMean E F := by
  let D (x : ℕ) := {z : Space ι W | z.1.1 = x}
  have hm (x : ℕ) : MeasurableSet (D x) := (Set.to_countable _).measurableSet
  have he : (fun z ↦ F z.1.1) =ᵐ[G.measure]
      fun z ↦ ∑ x ∈ E, (D x).indicator (fun _ ↦ F x) z := by
    filter_upwards [G.sample_ae] with z hz
    rw [sum_eq_single_of_mem z.1.1 hz]
    · exact (Set.indicator_of_mem (by rfl : z ∈ D z.1.1) (fun _ ↦ F z.1.1)).symm
    intro x _ hx
    exact Set.indicator_of_notMem (by exact Ne.symm hx : z ∉ D x) _
  rw [integral_congr_ae he,integral_finsetSum E
    (fun x _ ↦ (integrable_const (F x)).indicator (hm x)),complexMean,sum_div]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [integral_indicator_const _ (hm x),show G.measure.real (D x) = uniform E x from
    (G.sample_prob (fun y ↦ y = x)).trans (point_prob _ x)]
  simp [uniform,flag,hx,Complex.real_smul,div_eq_mul_inv,mul_comm]

theorem atom (F : ℕ → ℂ) (m : ι → Bool) (x : ι → ℤ) :
    weightedLaw G.measure (fun z ↦ F z.1.1) (actual P s L t m) x =
      complexMean E (fun y ↦ if readCounts P s W L t m y = x then F y else 0) := by
  rw [weightedLaw,←G.mean]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    by_cases hz : readCounts P s W L t m z.1.1 = x
    · have h : actual P s L t m z = x := hz
      simp only [Set.indicator_of_mem (by exact h : z ∈ {y | actual P s L t m y = x}),
        ite_eq_left hz]
    · have h : actual P s L t m z ≠ x := hz
      simp only [Set.indicator_of_notMem (by exact h : z ∉ {y | actual P s L t m y = x}),
        ite_eq_right hz]

end WithCounts

/-- The arithmetic vector (counts), before any projection. -/
def vector {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (L B t : ℝ) (m : ι → Bool) (x : ℕ) :=
  ∑ p ∈ observed L t B, score m p (order P s x p)

omit [Fintype ι] in
theorem readCounts_eq (hl : 0 < L) (ht : t ≤ M) (P : ι → ℤ[X]) (s : ι → ℤ)
    (m : ι → Bool) (x : ℕ) :
    readCounts P s (observed L M B) L t m x = vector P s L B t m x := by
  let W := observed L M B
  have he : W.filter (fun p : ℕ ↦ cutAt (exp L) t < (p:ℝ)) = observed L t B := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp,hq⟩
      exact mem_observed.mpr ⟨(mem_observed.mp hp).1,hq,(mem_observed.mp hp).2.2⟩
    · intro hp
      exact ⟨observed_mono hl ht hp,(mem_observed.mp hp).2.1⟩
  rw [vector,←he,sum_filter]
  exact sum_attach W (fun p : ℕ ↦
    if cutAt (exp L) t < (p:ℝ) then score m p (order P s x p) else 0)

def targetRate {ι : Type*} (P : ι → ℤ[X]) (j : ℕ) (i : ι) : ℝ≥0 := factorCount (P i) * j

def weightedError (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (F : ℕ → ℂ) (j : ℕ) (x : ι → ℤ) :=
  complexMean E (fun y ↦ if vector P s L B (j+α) m y = x then F y else 0) -
    complexMean E F * qC (targetRate P j) x

theorem WithCounts.weighted_eq {R : Matched P s E (observed L M B)} (G : WithCounts R)
    {α : ℝ} {j : ℕ} (hl : 0 < L) (ht : (j:ℝ)+α ≤ M) (m : ι → Bool) (F : ℕ → ℂ) :
    deviation G.measure (shiftedZ P s L α m) (targetRate P) (fun z ↦ F z.1.1) j =
      weightedError P s E L B α m F j := by
  funext x
  have hx : shiftedZ (W := observed L M B) P s L α m j = actual P s L (j+α) m := rfl
  rw [deviation,hx,G.atom F m x,G.mean,weightedError]
  simp_rw [readCounts_eq hl ht]

end
end
end PolynomialVisits.Valuations
