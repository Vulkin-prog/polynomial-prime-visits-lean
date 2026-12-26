module

public import PolynomialVisits.PairIndependence
public import PolynomialVisits.ScalarMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The vector increment law from the two-time assumptions alone -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open ProbabilityTheory
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M j l h : ℕ}

omit [IsProbabilityMeasure μ] in
theorem integer_poisson {Y : Ω → ℕ} {t : ℝ≥0} (hy : HasLaw Y (poissonMeasure t) μ)
    (z : ℤ) : μ.real {ω | (Y ω:ℤ) = z} = atom t z := by
  by_cases hz : 0 ≤ z
  · have he : {ω | (Y ω:ℤ) = z} = {ω | Y ω = z.toNat} := by ext ω; simp; omega
    rw [he,hy.measureReal_eq (p := fun y ↦ y = z.toNat) (measurableSet_singleton _),
      atom,ite_eq_left hz]
    exact poissonMeasure_real_singleton _ _
  · rw [show {ω | (Y ω:ℤ) = z} = ∅ by ext ω; simp; omega,measureReal_empty,atom,
      ite_eq_right hz]

def incRate (r : ι → ℕ → ℝ≥0) (j l : ℕ) (i : ι) := r i l - r i j

namespace Counts
variable (hn : Counts μ r N L M) (hj : j ∈ Icc L M) (hl : l ∈ Icc L M)
  (hjl : j ≤ l) (mx : ∀ i, Measurable (N i j)) (my : ∀ i, Measurable (N i l))

include hn hj hl hjl in
omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem independent_pairs :
    iIndepFun (fun i ω ↦ ((N i j ω:ℤ),(N i l ω:ℤ)-N i j ω)) μ := by
  exact (hn.coords j l hj hl hjl).comp
    (fun _ z ↦ ((z.1:ℤ),(z.2:ℤ)-z.1)) (fun _ ↦ .of_discrete)

include hn hj hl hjl mx my in
theorem independent_increments :
    IndepFun (liftN N j) (liftN N l - liftN N j) μ := by
  have hx (i : ι) : Measurable (fun ω ↦ (N i j ω:ℤ)) :=
    (Measurable.of_discrete (f := Nat.cast)).comp (mx i)
  have hy (i : ι) : Measurable (fun ω ↦ (N i l ω:ℤ)) :=
    (Measurable.of_discrete (f := Nat.cast)).comp (my i)
  refine independent_vectors hx (fun i ↦ (hy i).sub (hx i))
    (hn.independent_pairs hj hl hjl) ?_
  intro i
  obtain ⟨Y,_,hi,he⟩ := hn.inc i j l hj hl hjl
  have hc := hi.comp (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ)))
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ)))
  refine hc.congr .rfl ?_
  filter_upwards [he] with ω hw
  simp [Function.comp,liftN,← hw]

include hn hj hl hjl in
omit [Fintype ι] in
theorem rate_mono (i : ι) : r i j ≤ r i l := by
  obtain ⟨Y,_,_,he⟩ := hn.inc i j l hj hl hjl
  have hh : μ.real {ω | (N i l ω:ℤ) = 0} ≤ μ.real {ω | (N i j ω:ℤ) = 0} := by
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae (by
      filter_upwards [he] with ω hw
      simp [← hw]
      omega))
  rw [integer_poisson (hn.law i l hl),integer_poisson (hn.law i j hj)] at hh
  simpa [atom,mass,Real.exp_le_exp] using hh

include hn hj hl hjl mx my in
theorem increment_law (z : ι → ℤ) :
    μ.real {ω | (liftN N l - liftN N j) ω = z} = qMass (incRate r j l) z := by
  let W (i : ι) (ω : Ω) := (N i l ω:ℤ) - N i j ω
  have hi : iIndepFun W μ := (hn.independent_pairs hj hl hjl).comp
    (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hw (i : ι) : Measurable (W i) :=
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp (my i)).sub
      ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp (mx i))
  change (μ {ω | (fun i ↦ W i ω) = z}).toReal = _
  rw [vector_singleton hw hi,ENNReal.toReal_prod,qMass_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  obtain ⟨Y,hy,hi',he⟩ := hn.inc i j l hj hl hjl
  have hr : r i j ≤ r i l := hn.rate_mono hj hl hjl i
  have hp := poisson_increment (hn.law i j hj) hy hi' ((hn.law i l hl).congr he) hr
  refine Eq.trans ?_ (integer_poisson hp (z i))
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [he] with ω hω
  simp [W,← hω]
end Counts

end
end
end PolynomialVisits
