module

public import PolynomialVisits.PoissonChain
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PolynomialVisits.Increments

/-! # The countable probability space of the arithmetic sample and both model lists -/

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

namespace WithCounts

variable (G : WithCounts R)

def pmf : PMF (Space ι W) := ⟨fun z ↦ ENNReal.ofReal (G.law z),by
  refine CompleteLattice.summable.hasSum_iff.mpr ?_
  rw [←ENNReal.ofReal_tsum_of_nonneg G.weight.pos G.weight.sum,G.law_sum.tsum_eq,
    ENNReal.ofReal_one]⟩

def measure : Measure (Space ι W) := G.pmf.toMeasure

instance : IsProbabilityMeasure G.measure := by
  unfold measure
  infer_instance

theorem measure_prob (H : Space ι W → Prop) :
    G.measure {z | H z} = ENNReal.ofReal (prob G.law H) := by
  rw [measure,G.pmf.toMeasure_apply (Set.to_countable _).measurableSet,
    prob,ENNReal.ofReal_tsum_of_nonneg (G.weight.part H).pos (G.weight.part H).sum]
  refine tsum_congr fun z ↦ ?_
  by_cases hh : H z <;> simp [Set.indicator,hh,Matching.part,pmf]
  rfl

theorem real_prob (H : Space ι W → Prop) :
    G.measure.real {z | H z} = prob G.law H := by
  rw [Measure.real_def,G.measure_prob,ENNReal.toReal_ofReal (G.weight.prob_nonneg H)]


theorem sample_prob (A : ℕ → Prop) :
    G.measure.real {z | A z.1.1} = prob (uniform E) A := by
  rw [G.real_prob,G.first_event (fun z ↦ A z.1)]
  exact R.full.left_event (uniform_weight R.positive) A

end WithCounts

theorem point_prob {α : Type*} (μ : α → ℝ) (a : α) :
    prob μ (fun b ↦ b = a) = μ a := by
  unfold prob
  rw [tsum_eq_single a]
  · simp [Matching.part]
  · intro b hb
    simp [Matching.part,hb]

end
end
end PolynomialVisits.Valuations
