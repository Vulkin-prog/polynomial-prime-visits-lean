module

public import PolynomialVisits.Mass
public import PolynomialVisits.PoissonChaos
public import PolynomialVisits.HilbertExpansion

/-! # Indicator vectors and Charlier coefficients

Self-duality gives the diagonal Parseval identity for one cell by
interchanging its coordinates with the multi-index. This works even
when the ambient probability space contains other random variables.
-/

namespace PolynomialVisits
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal InnerProductSpace

@[expose] public section
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h i : ℕ}

def cell (x y : ι → ℕ) : ℝ := by
  classical
  exact if y = x then 1 else 0

def cellAt (N : ι → ℕ → Ω → ℕ) (i : ℕ) (x : ι → ℕ) (ω : Ω) : ℝ :=
  cell x (fun a ↦ N a i ω)

def cellVector (μ : Measure Ω) (N : ι → ℕ → Ω → ℕ) (i : ℕ) (x : ι → ℕ) :=
  realVector μ (cellAt N i x)

def basisAt (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (i : ℕ) (α : ι → ℕ) := realVector μ (polyAt r N i α)

theorem weight_pi (t : ι → ℝ≥0) (x : ι → ℕ) :
    (Measure.pi (fun a ↦ poissonMeasure (t a))).real {x} = poissonWeight t x := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact prod_congr rfl fun a _ ↦ poissonMeasure_real_singleton _ _

namespace Counts
variable (hn : Counts μ r N L M) (hi : i ∈ Icc L M)
include hn hi

theorem vector_law :
    HasLaw (fun ω a ↦ N a i ω) (Measure.pi (fun a ↦ poissonMeasure (r a i))) μ := by
  have hm := fun a ↦ (hn.law a i hi).aemeasurable
  have hd : iIndepFun (fun a ↦ N a i) μ :=
    (hn.coords i i hi hi le_rfl).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  refine ⟨AEMeasurable.of_eval hm, ?_⟩
  rw [hd.map_fun_eq_pi_map hm]
  exact congrArg Measure.pi (funext fun a ↦ (hn.law a i hi).map_eq)

theorem cell_int (x : ι → ℕ) (f : (ι → ℕ) → ℝ) :
    (∫ ω, cellAt N i x ω * f (fun a ↦ N a i ω) ∂μ) =
      poissonWeight (fun a ↦ r a i) x * f x := by
  classical
  refine ((HasMean.comp_iff (hn.vector_law hi) (fun y ↦ cell x y * f y)).mpr ?_).2
  rw [HasMean.discrete]
  refine (hasSum_ite_eq x _).congr_fun fun y ↦ ?_
  rw [weight_pi]
  by_cases hxy : y = x <;> simp [hxy, cell]

variable [IsProbabilityMeasure μ]

theorem cell_L2 (x : ι → ℕ) : MemLp (cellAt N i x) 2 μ := by
  have hm : AEMeasurable (cellAt N i x) μ :=
    (Measurable.of_discrete (f := cell x)).comp_aemeasurable (hn.vector_law hi).aemeasurable
  apply memLp_of_bounded (a := 0) (b := 1) _ hm.aestronglyMeasurable
  filter_upwards with ω
  unfold cellAt cell
  split <;> simp

theorem cell_inner (x y : ι → ℕ) :
    ⟪cellVector μ N i x, cellVector μ N i y⟫_ℂ =
    ((poissonWeight (fun a ↦ r a i) x * cell y x : ℝ) : ℂ) := by
  rw [cellVector, cellVector, realVector_inner (hn.cell_L2 hi _) (hn.cell_L2 hi _)]
  exact congrArg Complex.ofReal (hn.cell_int hi x (cell y))

theorem cell_diag (x : ι → ℕ) :
    ⟪cellVector μ N i x, cellVector μ N i x⟫_ℂ = (poissonWeight (fun a ↦ r a i) x : ℂ) := by
  rw [hn.cell_inner hi]
  simp [cell]

theorem cell_sq (x : ι → ℕ) :
    ‖cellVector μ N i x‖ ^ 2 = poissonWeight (fun a ↦ r a i) x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm.trans (hn.cell_diag hi x)

variable (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h)
include ht

theorem orthonormal : Orthonormal ℂ (basisAt μ r N i) := by
  classical
  refine orthonormal_iff_ite.mpr fun α β ↦ ?_
  rw [basisAt, basisAt, realVector_inner (hn.memLp ht hi _) (hn.memLp ht hi _)]
  split
  next he =>
    subst β
    simp_rw [← sq, hn.norm_sq ht hi, Complex.ofReal_one]
  next he => rw [hn.other ht hi hi _ _ he, Complex.ofReal_zero]

theorem cell_coeff (x α : ι → ℕ) :
    ⟪cellVector μ N i x, basisAt μ r N i α⟫_ℂ =
      ((poissonWeight (fun a ↦ r a i) x * charlierProd (fun a ↦ r a i) α x : ℝ) : ℂ) := by
  rw [cellVector, basisAt, realVector_inner (hn.cell_L2 hi _) (hn.memLp ht hi _)]
  exact congrArg Complex.ofReal (hn.cell_int hi x (charlierProd (fun a ↦ r a i) α))

theorem poly_square_sum (x : ι → ℕ) :
    HasSum (fun α ↦ poissonWeight (fun a ↦ r a i) α *
      charlierProd (fun a ↦ r a i) x α ^ 2) 1 := by
  have he : HasMean μ (fun ω ↦ polyAt r N i x ω ^ 2) 1 :=
    ⟨(hn.memLp ht hi x).integrable_sq, hn.norm_sq ht hi x⟩
  have hf := (HasMean.comp_iff (hn.vector_law hi)
    (fun α ↦ charlierProd (fun a ↦ r a i) x α ^ 2)).mp he
  rw [HasMean.discrete] at hf
  simpa only [weight_pi] using hf

/-- Parseval for a point indicator. -/
theorem cell_parseval (x : ι → ℕ) :
    HasSum (fun α ↦ ‖⟪basisAt μ r N i α, cellVector μ N i x⟫_ℂ‖ ^ 2)
      (‖cellVector μ N i x‖ ^ 2) := by
  have he := (hn.poly_square_sum hi ht x).mul_left (poissonWeight (fun a ↦ r a i) x)
  rw [mul_one] at he
  rw [hn.cell_sq hi]
  refine he.congr_fun fun α ↦ ?_
  rw [norm_inner_symm, hn.cell_coeff hi ht, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← poissonWeight_symm (fun a ↦ ht.pos a i hi) α x]
  ring

end Counts
end
end
end PolynomialVisits
