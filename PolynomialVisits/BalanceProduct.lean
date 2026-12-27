module

public import PolynomialVisits.BalancePrime
public import PolynomialVisits.ShiftBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed product law on all primes up to a cutoff -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative
open scoped Topology NNReal
variable {g : ℕ → ℝ} {C : ℝ} {p : ℕ} {P : Unit → ℤ[X]} {s : Unit → ℤ}
  {T : Finset ℕ}

theorem signed_box {I α : Type*} [Fintype I] {u : I → α → ℝ} {v : I → ℝ}
    (h : ∀ i, HasSum (u i) (v i)) (hs : Summable (fun x : I → α ↦ ∏ i, u i (x i))) :
    HasSum (fun x : I → α ↦ ∏ i, u i (x i)) (∏ i, v i) := by
  let E (T : Finset α) := Fintype.piFinset (fun _ : I ↦ T)
  have he : Tendsto E atTop atTop := by
    refine tendsto_atTop.2 fun V ↦ ?_
    filter_upwards [eventually_ge_atTop (univ.biUnion (fun i : I ↦ V.image (fun z ↦ z i)))]
      with T hT
    exact fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦ hT (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_image.mpr ⟨x,hx,rfl⟩⟩)
  have hh := tendsto_finsetProd (f := fun i T ↦ ∑ x ∈ T, u i x) univ
    (fun i _ ↦ show Tendsto _ atTop (𝓝 (v i)) from h i)
  have hl : Tendsto (fun S ↦ ∑ x ∈ E S, ∏ i, u i (x i)) atTop (𝓝 (∏ i, v i)) :=
    hh.congr fun T ↦ prod_univ_sum (fun _ ↦ T) u
  have ht := hs.hasSum
  rw [←tendsto_nhds_unique (Tendsto.comp ht he) hl]
  exact ht

def productTest {T : Finset ℕ} (g : ℕ → ℝ) (i : T → Unit → ℕ) :=
  ∏ p : T, g (i p ())

theorem SignedTest.product (hg : SignedTest g) (i : T → Unit → ℕ) :
    |productTest g i| ≤ 1 := by
  rw [productTest,abs_prod]
  exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hg.bound _)

def balance (P : Unit → ℤ[X]) (s : Unit → ℤ) (T : Finset ℕ) (g : ℕ → ℝ) :=
  ∏ p : T, signedFactor P s p g

theorem RootLimit.balance_law (H : RootLimit P C) (hp : ∀ p ∈ T, p.Prime) (hg : SignedTest g)
    (s : Unit → ℤ) :
    HasSum (fun i ↦ distribution P s T i * productTest g i) (balance P s T g) := by
  have hs : Summable (fun i ↦ distribution P s T i * productTest g i) := by
    refine Summable.of_norm_bounded (H.model_law hp s).summable fun i ↦ ?_
    have hi := distribution_nonneg hp P s i
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hi]
    exact mul_le_of_le_one_right hi (hg.product i)
  simp only [distribution,productTest,←prod_mul_distrib] at hs ⊢
  exact signed_box (u := fun (p : T) i ↦ exactMass P s p i * g (i ()))
    (fun p ↦ H.signed_law (hp p p.2) hg s) hs

theorem RootLimit.balance_bound (H : RootLimit P C) (hp : ∀ p ∈ T, p.Prime) (hg : SignedTest g)
    (s : Unit → ℤ) :
    |balance P s T g| ≤ exp (-2*(∑ p ∈ T, (rho (P ()) p:ℝ)/p) + (2*C+2*C^2)*squareSeries) := by
  rw [balance,abs_prod]
  refine (prod_le_prod₀ (fun p _ ↦ abs_nonneg _)
    (fun (p : T) _ ↦ H.signed_bound (hp p p.2) hg s)).trans ?_
  rw [←Real.exp_sum,exp_le_exp,sum_add_distrib,←mul_sum]
  have he : ∑ p : T, (hitRate P p ():ℝ) = ∑ p ∈ T, (rho (P ()) p:ℝ)/p := by
    rw [sum_subtype T (p := (· ∈ T)) (fun _ ↦ Iff.rfl)]
    simp [hitRate,primeRate]
    infer_instance
  rw [he]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left (squareSeries_bound T)
    (by have := H.pos; positivity)))
  rw [sum_subtype T (p := (· ∈ T)) (fun _ ↦ Iff.rfl),mul_sum]
  exact le_of_eq (sum_congr rfl fun p _ ↦ by ring)

end Valuations

end
end
end PolynomialVisits
