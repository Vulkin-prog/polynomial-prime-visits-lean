module

public import PolynomialVisits.KLProjected
public import PolynomialVisits.EntropyTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected square error for matched means in every dimension -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {κ : Type*} [Fintype κ] {φ : (ι → ℤ) →+ (κ → ℤ)}
  {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ} {m : ℕ → ι → ℝ≥0}
  {b : ι → ℝ} {C D B E P K A : ℝ} {k : κ → ℤ}

theorem push_embed {X Y E T : Type*} [NormedAddCommGroup E]
    {u : X → Y} (hu : Function.Injective u) {f : Y → E} (hz : ∀ y ∉ Set.range u, f y = 0)
    (φ : Y → T) (k : T) :
    pushMass (φ ∘ u) (f ∘ u) k = pushMass φ f k := by
  let e (x : (φ ∘ u) ⁻¹' {k}) : φ ⁻¹' {k} := ⟨u x.val,x.property⟩
  have he : Function.Injective e := fun _ _ h ↦ Subtype.ext (hu (congrArg Subtype.val h))
  apply he.tsum_eq (f := fun z ↦ f z)
  intro z hz'
  have hu' : z.val ∈ Set.range u := by
    by_contra h
    exact hz' (hz _ h)
  obtain ⟨x,hx⟩ := hu'
  exact ⟨⟨x,by change φ (u x) = k; rw [hx];exact z.property⟩,Subtype.ext hx⟩

omit [DecidableEq ι] [Fintype κ] in
theorem push_grid (φ : (ι → ℤ) →+ (κ → ℤ)) {X : Ω → ι → ℤ}
    (hm : Measurable X) (hx : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i) (k : κ → ℤ) :
    pushMass (φ ∘ asInt) (lawGrid μ X) k = μ.real {ω | φ (X ω) = k} :=
  (push_embed asInt_injective (f := fun x ↦ μ.real {ω | X ω = x})
    (negative_atom hx) φ k).trans (push_probability φ hm k)

omit [DecidableEq ι] [Fintype κ] in
theorem push_product (φ : (ι → ℤ) →+ (κ → ℤ)) (t : ι → ℝ≥0) (k : κ → ℤ) :
    pushMass (φ ∘ asInt) (poissonWeight t) k = pushMass φ (qMass t) k := by
  have he : poissonWeight t = qMass t ∘ asInt := funext fun _ ↦ (qMass_asInt _ _).symm
  rw [he]
  exact push_embed asInt_injective (fun x hx ↦ ite_eq_right (fun hu ↦ hx (asInt_range x hu))) φ k

def unweightedGap (μ : Measure Ω) (Z : ℕ → Ω → ι → ℤ) (m : ℕ → ι → ℝ≥0)
    (φ : (ι → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :=
  ((μ.real {ω | φ (Z j ω) = k} - pushMass φ (qMass (m j)) k : ℝ):ℂ)

/-- (unwl2), together with the sum of squared ℓ¹ norms. The probability
mass of the actual counts and the entropy bound refer to the full lattice. -/
theorem PoissonBounds.unweighted (h : PoissonBounds φ B E K)
    (hm : ∀ j ∈ J, Measurable (Z j)) (hx : ∀ j ∈ J, ∀ᵐ ω ∂μ, ∀ i, 0 ≤ Z j ω i)
    (hp : ∀ j ∈ J, Matched (lawGrid μ (Z j)) (m j))
    (hr : ∀ j ∈ J, LinearRange b (m j) j B E)
    (hP : 0 ≤ P) (hu : ∀ j ∈ J, ∀ k, atomScale (Fintype.card κ) j *
      μ.real {ω | φ (Z j ω) = k} ≤ P)
    (hk : ∀ j ∈ J, FiniteKL (lawGrid μ (Z j)) (poissonWeight (m j)))
    (hs : ∑ j ∈ J, relative μ Z m j ≤ A) :
    (∀ j ∈ J, Summable (unweightedGap μ Z m φ j)) ∧
    ∑ j ∈ J, lawCost (atomScale (Fintype.card κ) j) (unweightedGap μ Z m φ j) ≤
      (2+P+K) * 2 * A := by
  have hq (j) := (poisson_matched (m j)).toMassOne
  have he (j) (hj : j ∈ J) : unweightedGap μ Z m φ j =
      pushMass (φ ∘ asInt) (gap (lawGrid μ (Z j)) (poissonWeight (m j))) := by
    funext k
    rw [pushMass_gap (hp j hj).toMassOne (hq j),push_grid φ (hm j hj) (hx j hj),push_product]
    rfl
  constructor
  · intro j hj
    rw [he j hj]
    exact (pushMass_sum _ (gap_summable (hp j hj).toMassOne (hq j))).summable
  have hK := h.positive
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (2+P+K) * 2))
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [he j hj]
  exact projected_kl (hp j hj).toMassOne (hq j) (hp j hj).dominated (hk j hj)
    (atomScale_nonneg _ _) hK.le hP
    (fun k ↦ by rw [push_product];exact h.peak (hr j hj) k)
    (fun k ↦ by rw [push_grid φ (hm j hj) (hx j hj)];exact hu j hj k)

end
end
end PolynomialVisits
