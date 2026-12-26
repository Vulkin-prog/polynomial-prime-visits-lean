module

public import PolynomialVisits.FarVisits
public import PolynomialVisits.VisitTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The centered and scaled complex L² vectors for the visit estimate -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open scoped InnerProductSpace
variable {Ω κ : Type*} [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : Ω → κ → ℤ}
  {F : Ω → ℂ} {a : ℕ → κ → ℤ} {j l : ℕ} {S : Finset ℕ}

def hit (X : Ω → κ → ℤ) (x : κ → ℤ) := {ω | X ω = x}.indicator (1 : Ω → ℝ)

def centeredHit (μ : Measure Ω) (X : Ω → κ → ℤ) (x : κ → ℤ) (j : ℕ) (ω : Ω) :=
  atomScale (Fintype.card κ) j * (hit X x ω - hitProb μ X x)

def visitBasis (μ : Measure Ω) (Z : ℕ → Ω → κ → ℤ) (a : ℕ → κ → ℤ) (j : ℕ) :=
  realVector μ (centeredHit μ (Z j) (a j) j)

def visitCoeff (μ : Measure Ω) (F : Ω → ℂ) (X : Ω → κ → ℤ) (x : κ → ℤ) :=
  weightedLaw μ F X x - (∫ ω, F ω ∂μ) * (hitProb μ X x : ℂ)

theorem hit_mean (hx : Measurable X) (x : κ → ℤ) :
    HasMean μ (hit X x) (hitProb μ X x) := by
  have hm := measurableSet_eq_fun hx (measurable_const (a := x))
  exact ⟨(integrable_const 1).indicator hm,integral_indicator_one hm⟩

theorem hit_pair (hx : Measurable X) (hy : Measurable Y) (x y : κ → ℤ) :
    HasMean μ (fun ω ↦ hit X x ω * hit Y y ω) (jointHit μ X Y x y) := by
  have hm : MeasurableSet {ω | X ω = x ∧ Y ω = y} :=
    (measurableSet_eq_fun hx measurable_const).inter (measurableSet_eq_fun hy measurable_const)
  have he : (fun ω ↦ hit X x ω * hit Y y ω) =
      {ω | X ω = x ∧ Y ω = y}.indicator (1 : Ω → ℝ) := by
    funext ω
    by_cases h : X ω = x <;> by_cases k : Y ω = y <;> simp [hit,Set.indicator,h,k]
  rw [he]
  exact ⟨(integrable_const 1).indicator hm,integral_indicator_one hm⟩

theorem centeredHit_mem (hx : Measurable X) (x : κ → ℤ) (j : ℕ) :
    MemLp (centeredHit μ X x j) 2 μ := by
  have hh : MemLp (hit X x) 2 μ :=
    (memLp_const (1:ℝ)).indicator (measurableSet_eq_fun hx measurable_const).nullMeasurableSet
  exact (hh.sub (memLp_const (hitProb μ X x))).const_mul _

variable {Z : ℕ → Ω → κ → ℤ}

theorem visitBasis_inner (hx : Measurable (Z j)) (hy : Measurable (Z l)) (a : ℕ → κ → ℤ) :
    ‖⟪visitBasis μ Z a j,visitBasis μ Z a l⟫_ℂ‖ = hitCov μ Z a j l := by
  let p := hitProb μ (Z j) (a j)
  let u := hitProb μ (Z l) (a l)
  have he := (hit_pair (μ := μ) hx hy (a j) (a l)).sub
    ((hit_mean (μ := μ) hy (a l)).mul p)
  have hh := he.sub ((((hit_mean (μ := μ) hx (a j)).sub (HasMean.one.mul p))).mul u)
  have hv : HasMean μ (fun ω ↦ centeredHit μ (Z j) (a j) j ω * centeredHit μ (Z l) (a l) l ω)
      (atomScale (Fintype.card κ) j * atomScale (Fintype.card κ) l *
        (jointHit μ (Z j) (Z l) (a j) (a l) - p*u)) := by
    refine (hh.mul (atomScale (Fintype.card κ) j * atomScale (Fintype.card κ) l)).congr ?_ ?_
    · intro ω
      unfold centeredHit p u
      ring
    · unfold p u
      ring
  rw [visitBasis,visitBasis,realVector_inner (centeredHit_mem hx _ _) (centeredHit_mem hy _ _),
    Complex.norm_real,Real.norm_eq_abs,hv.2,abs_mul,
    abs_of_nonneg (mul_nonneg (atomScale_nonneg _ _) (atomScale_nonneg _ _))]
  rfl

theorem visitBasis_coeff (hx : Measurable (Z j)) (a : ℕ → κ → ℤ) (hF : MemLp F 2 μ) :
    ⟪visitBasis μ Z a j,hF.toLp F⟫_ℂ =
      (atomScale (Fintype.card κ) j:ℂ) * visitCoeff μ F (Z j) (a j) := by
  let s := {ω | Z j ω = a j}
  let p := (hitProb μ (Z j) (a j) : ℂ)
  have he (ω) : F ω * (centeredHit μ (Z j) (a j) j ω:ℂ) =
      (atomScale (Fintype.card κ) j:ℂ) * (s.indicator F ω - F ω * p) := by
    by_cases hw : Z j ω = a j <;> simp [centeredHit,hit,s,Set.indicator,p,hw] <;> ring
  have hi := hF.integrable (by norm_num)
  rw [visitBasis,realVector_coeff (centeredHit_mem hx _ _) hF]
  simp_rw [he]
  have hs : MeasurableSet s := measurableSet_eq_fun hx measurable_const
  rw [integral_const_mul,integral_sub (hi.indicator hs) (hi.mul_const p),integral_mul_const]
  rfl

end
end
end PolynomialVisits
