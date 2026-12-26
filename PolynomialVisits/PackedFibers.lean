module

public import PolynomialVisits.LiftLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary projected Poisson maximum via disjoint translates -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {t : ι → ℝ≥0} {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {j H B : ℝ} {k w : κ → ℤ} {n : ℕ}

/-- The box may contain any finite set of points of the product. -/
theorem finite_product_bound (g : ι → ℤ → ℝ) (hg : ∀ i z, 0 ≤ g i z)
    (hh : ∀ i, ∀ T : Finset ℤ, ∑ z ∈ T, g i z ≤ B) (S : Finset (ι → ℤ)) :
    ∑ x ∈ S, ∏ i, g i (x i) ≤ B ^ Fintype.card ι := by
  let T (i : ι) := S.image (fun x ↦ x i)
  have he : S ⊆ Fintype.piFinset T := fun x hx ↦ Fintype.mem_piFinset.mpr
    fun i ↦ mem_image.mpr ⟨x,hx,rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg he
    (fun x _ _ ↦ prod_nonneg (fun i _ ↦ hg i (x i)))).trans ?_
  rw [← prod_univ_sum T g]
  have h := prod_le_prod₀ (s := univ) (f := fun i ↦ ∑ z ∈ T i, g i z)
    (g := fun _ ↦ B) (fun i _ ↦ sum_nonneg (fun z _ ↦ hg i z))
    (fun i _ ↦ hh i (T i))
  rwa [prod_const,card_univ] at h

theorem packed (hl : Lifts φ l) (t : ι → ℝ≥0)
    (n : ℕ) (k : κ → ℤ)
    (hm : ∀ i, ∀ T : Finset ℤ, ∑ z ∈ T, shiftMajorant (t i) (n * liftSize l) z ≤ B)
    (S : Finset (φ ⁻¹' {k})) :
    ((n:ℝ)+1)^Fintype.card κ * (∑ x ∈ S, qMass t x) ≤ B ^ Fintype.card ι := by
  let g (i : ι) := shiftMajorant (t i) (n * liftSize l)
  let f (z : (φ ⁻¹' {k}) × (κ → ℤ)) := z.1.val + liftVector l z.2
  have hh := finite_product_bound g (fun i ↦ shiftMajorant_nonneg _ _) hm
    ((S ×ˢ shiftCube κ n).image f)
  rw [sum_image (hl.disjoint_fibers k).injOn,sum_product_right] at hh
  have he : ((n:ℝ)+1)^Fintype.card κ * (∑ x ∈ S, qMass t x) =
      ∑ _ ∈ shiftCube κ n, ∑ x ∈ S, qMass t x := by
    rw [sum_const,nsmul_eq_mul,shiftCube_size]
    push_cast
    rfl
  rw [he]
  refine le_trans (sum_le_sum fun y hy ↦ sum_le_sum fun x _ ↦ ?_) hh
  rw [qMass_prod]
  refine prod_le_prod₀ (fun _ _ ↦ atom_nonneg _ _) fun i _ ↦ shiftMajorant_le (t i) ?_
  change |x.val i - (x.val i + liftVector l y i)| ≤ _
  rw [← sub_sub,sub_self,zero_sub,abs_neg]
  exact liftVector_cube l hy i

def maxPrice (d n : ℕ) (H : ℝ) := (1 + (2*(n:ℝ)+1) / √H)^d

theorem local_max_cost {s : ℝ≥0} (hh : 0 < H) (hj : 1 ≤ j) (hs : H*j ≤ (s:ℝ))
    (n : ℕ) (T : Finset ℤ) :
    ∑ z ∈ T, shiftMajorant s (⌊√j⌋₊ * n) z ≤ 1 + (2*(n:ℝ)+1) / √H := by
  have hj' : 0 < j := by linarith
  have hs' : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) hs
  refine (shiftMajorant_sum hs' T _).trans (add_le_add le_rfl ?_)
  rw [mul_one_div,Nat.cast_mul]
  have hn : 2 * (↑⌊√j⌋₊ * (n:ℝ)) + 1 ≤ (2*(n:ℝ)+1)*√j := by
    have hu := mul_le_mul_of_nonneg_right (Nat.floor_le (sqrt_nonneg j)) (Nat.cast_nonneg n)
    have hv : 1 ≤ √j := by simpa using sqrt_le_sqrt hj
    linarith
  have hm := sqrt_le_sqrt hs
  rw [sqrt_mul hh.le] at hm
  exact (div_le_div₀ (by positivity) hn (by positivity) hm).trans_eq
    (mul_div_mul_right _ _ (sqrt_pos.mpr hj').ne')

/-- (pcmax). Translate any finite subset of a fiber by a lattice lift of
a small cube. The translates are disjoint. Total variation in one
coordinate controls the common majorant. -/
theorem Lifts.pcmax (hl : Lifts φ l) (hh : 0 < H) (hj : 1 ≤ j)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (k : κ → ℤ) :
    √j ^ Fintype.card κ * pushMass φ (qMass t) k ≤ maxPrice (Fintype.card ι) (liftSize l) H := by
  have hs := (qMass_sum t).summable.subtype (· ∈ φ ⁻¹' {k})
  rw [pushMass, ← tsum_mul_left]
  refine (hs.mul_left (√j ^ Fintype.card κ)).tsum_le_of_sum_le fun T ↦ ?_
  rw [← mul_sum]
  have hu := pow_le_pow_left₀ (sqrt_nonneg j) (Nat.lt_floor_add_one (√j)).le (Fintype.card κ)
  exact (mul_le_mul_of_nonneg_right hu (sum_nonneg fun _ _ ↦ qMass_nonneg _ _)).trans
    (packed hl t _ k (fun i ↦ local_max_cost hh hj (ht i) (liftSize l)) T)

end
end
end PolynomialVisits
