module

public import PolynomialVisits.BlockTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Probability masses on a product of lattices of different ranks -/

namespace PolynomialVisits.Blocks
open Finset Filter Real Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

universe u v w
variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {X : I → Type w} {p : ∀ i, (J i → ℕ) → ℝ} {a : ∀ i, J i → ℝ≥0}
    {y : ∀ i, J i → ℝ} {g : I → ℝ} {j : ℝ}

theorem dependent_mass {f : ∀ i, X i → ℝ} (hf : ∀ i x, 0 ≤ f i x)
    (h : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun x : ∀ i, X i ↦ ∏ i, f i (x i)) (∏ i, g i) := by
  let E (T : ∀ i, Finset (X i)) := Fintype.piFinset T
  refine box_limit (E := E) (fun x ↦ prod_nonneg (fun i _ ↦ hf i _)) ?_ ?_ ?_
  · intro S T h x hx
    exact Fintype.mem_piFinset.mpr fun i ↦ h i (Fintype.mem_piFinset.mp hx i)
  · intro V
    refine ⟨fun i ↦ V.image (fun z ↦ z i),fun x hx ↦ ?_⟩
    exact Fintype.mem_piFinset.mpr fun i ↦ mem_image.mpr ⟨x,hx,rfl⟩
  · have hh (i : I) : Tendsto (fun T : ∀ i, Finset (X i) ↦ T i) atTop atTop := by
      refine tendsto_atTop.2 fun U ↦ ?_
      filter_upwards [eventually_ge_atTop (Function.update (fun j ↦ (∅ : Finset (X j))) i U)]
        with T hT
      simpa using hT i
    have hu := tendsto_finsetProd (f := fun i (T : ∀ i, Finset (X i)) ↦ ∑ z ∈ T i, f i z) univ
      (fun i _ ↦ (show Tendsto _ atTop (𝓝 (g i)) from h i).comp (hh i))
    exact hu.congr fun T ↦ prod_univ_sum T f

theorem finite_product {f : ∀ i, X i → ℝ} (hf : ∀ i x, 0 ≤ f i x)
    (T : Finset (∀ i, X i)) :
    ∑ x ∈ T, ∏ i, f i (x i) ≤ ∏ i, ∑ a ∈ T.image (fun z ↦ z i), f i a := by
  rw [prod_univ_sum (fun i ↦ T.image (fun z ↦ z i)) f]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Fintype.mem_piFinset.mpr
    (fun i ↦ mem_image.mpr ⟨x,hx,rfl⟩)) (fun x _ _ ↦ prod_nonneg fun i _ ↦ hf i _)

def reblock (J : I → Type u) : ((Σ i, J i) → ℕ) ≃ (∀ i, J i → ℕ) where
  toFun x i b := x ⟨i,b⟩
  invFun x b := x b.1 b.2
  left_inv _ := rfl
  right_inv _ := rfl

def bundle (p : ∀ i, (J i → ℕ) → ℝ) (x : (Σ i, J i) → ℕ) :=
  ∏ i, p i (reblock J x i)

omit [∀ i, Fintype (J i)] in
theorem bundle_mass (hp : ∀ i, MassOne (p i)) : MassOne (bundle p) := by
  refine ⟨fun x ↦ prod_nonneg (fun i _ ↦ (hp i).nonneg _),?_⟩
  have hh := dependent_mass (fun i ↦ (hp i).nonneg) (fun i ↦ (hp i).total)
  rw [prod_const_one] at hh
  exact (reblock J).hasSum_iff.mpr hh

omit [∀ i, Fintype (J i)] in
theorem bundle_moment (hp : ∀ i, MassOne (p i)) (i : I) {F : (J i → ℕ) → ℝ} {b : ℝ}
    (hF : ∀ x, 0 ≤ F x) (h : HasSum (fun x ↦ p i x * F x) b) :
    HasSum (fun x ↦ bundle p x * F (reblock J x i)) b := by
  let f := Function.update (fun j (_ : J j → ℕ) ↦ (1:ℝ)) i F
  let g := Function.update (fun _ : I ↦ (1:ℝ)) i b
  have hf (k : I) (x : J k → ℕ) : 0 ≤ p k x * f k x := by
    refine mul_nonneg ((hp k).nonneg _) ?_
    by_cases hk : k = i
    · subst k; simpa [f] using hF x
    simp [f,hk]
  have hg (k : I) : HasSum (fun x ↦ p k x * f k x) (g k) := by
    by_cases hk : k = i
    · subst k; simpa [f,g] using h
    simpa [f,g,hk] using (hp k).total
  have hu := dependent_mass hf hg
  rw [prod_eq_single i (fun k _ hk ↦ by simp [g,hk]) (by simp),show g i = b by simp [g]] at hu
  refine ((reblock J).hasSum_iff.mpr hu).congr_fun fun x ↦ ?_
  simp only [Function.comp_apply,prod_mul_distrib,bundle]
  rw [prod_eq_single (f := fun j ↦ f j (reblock J x j)) i
    (fun k _ hk ↦ by simp [f,hk]) (by simp)]
  simp [f]

omit [∀ i, Fintype (J i)] in
theorem bundle_matched (hp : ∀ i, PolynomialVisits.Matched (p i) (a i)) :
    PolynomialVisits.Matched (bundle p) (joinBlocks a) := by
  refine ⟨bundle_mass (fun i ↦ (hp i).toMassOne),?_⟩
  rintro ⟨i,b⟩
  exact bundle_moment (fun i ↦ (hp i).toMassOne) i (F := fun x ↦ x b)
    (fun _ ↦ Nat.cast_nonneg _) ((hp i).moment b)

theorem bundle_fourth (hp : ∀ i, MassOne (p i)) (hf : ∀ i, Fourth (p i) (y i) j (g i)) :
    Fourth (bundle p) (joinBlocks y) j (Fintype.card I * ∑ i, g i) := by
  let F (i : I) := fun x ↦ distanceSq (y i) x ^ 2
  have hh (i : I) (x : J i → ℕ) : 0 ≤ p i x * F i x :=
    mul_nonneg ((hp i).nonneg _) (sq_nonneg _)
  have he (x : (Σ i, J i) → ℕ) :
      distanceSq (joinBlocks y) x ^ 2 ≤ Fintype.card I * ∑ i, F i (reblock J x i) := by
    have hu := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1:ℝ))
      (fun i ↦ distanceSq (y i) (reblock J x i))
    rw [distanceSq,Fintype.sum_sigma]
    simpa [F,one_pow,one_mul,distanceSq,reblock,joinBlocks] using hu
  intro T
  have ht (i : I) : ∑ x ∈ T, bundle p x * F i (reblock J x i) ≤ g i * j^2 := by
    have hs := summable_of_sum_le (hh i) (hf i)
    have hu := bundle_moment hp i (F := F i) (fun _ ↦ sq_nonneg _) hs.hasSum
    exact (hu.summable.sum_le_tsum T fun _ _ ↦
      mul_nonneg ((bundle_mass hp).nonneg _) (sq_nonneg _)).trans
        (hu.tsum_eq.le.trans (Real.tsum_le_of_sum_le (hh i) (hf i)))
  rw [mul_assoc,Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ ↦ ht i)) (Nat.cast_nonneg _))
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [←Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he x) ((bundle_mass hp).nonneg _)

omit [∀ i, Fintype (J i)] in
theorem bundle_law {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Z : ∀ i, ℕ → Ω i → J i → ℤ) (k : ℕ) :
    lawGrid (Measure.pi μ) (joinActual Z k) = bundle (fun i ↦ lawGrid (μ i) (Z i k)) := by
  funext x
  let E := fun i ↦ {z | Z i k z = asInt (reblock J x i)}
  have hh : {z | joinActual Z k z = asInt x} = {z | ∀ i, z i ∈ E i} := by
    ext z
    constructor
    · intro he i
      exact funext fun b ↦ congrFun (show joinActual Z k z = asInt x from he) ⟨i,b⟩
    · intro he
      exact funext fun b ↦ congrFun (show Z b.1 k (z b.1) = asInt (reblock J x b.1)
        from he b.1) b.2
  unfold lawGrid
  rw [hh]
  exact real_rectangle μ E

end
end
end PolynomialVisits.Blocks
