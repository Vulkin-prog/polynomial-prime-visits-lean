module

public import PolynomialVisits.BlockOptimal
public import PolynomialVisits.OccupationTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The arithmetic occupation estimate on the full integer sample -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations Occupation
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ]
    {l : κ → (Σ i, J i) → ℤ} {T : ℕ} {K R : ℝ}
    (hφ : Function.Surjective φ) (hl : Lifts φ l)
    (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hk : 0 ≤ K) (hp : PeakBound P H σ B c φ K)
    (hq : PoissonBounds φ (ceiling P) (2 * allowance P c) R)

variable [Nonempty I]

def countPrice (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B R : ℝ)
    (q : ℕ) :=
  actualCost (Fintype.card (Σ i, J i)) (moment J c σ B) R (rate J σ B)
    (cost J c σ B 0) q

include D hd hl hq in
theorem Prepared.ratio_estimate (ht : (T:ℝ) ≤ M) (hT : 0 < T)
    (m : ∀ i, J i → Bool) (k : ℕ → κ → ℤ) (q : ℕ) :
    (∫ z, Occupation.ratio (Fintype.card κ) (projected P s L M B m φ) k T z ^ q ∂G.measure) ≤
      countPrice J c σ B R q := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hg : grid (Icc 1 T) T M 0 := ⟨le_rfl,zero_le_one,by simpa using ht,le_rfl⟩
  have ha := D.approximation G 0
  have hh := D.main_range hg G m
  have hL := zero_lt_one.trans_le D.length
  have hc : 0 < rate J σ B := common_pos _ fun i ↦ tailRate_pos (J i) D.sigma D.base
  let b (w : (Σ i, J i) → ℤ) (j : ℕ) := k j - φ w
  let E (j : ℕ) := exceptional P s L M B j
  have hu {j : ℕ} (hj : j ∈ beforeEnd L T) : (j:ℝ) ≤ M :=
    (Nat.cast_le.mpr (mem_Icc.mp (mem_sdiff.mp hj).1).2).trans ht
  have he (j) (hj : j ∈ beforeEnd L T) (z) (hz : z ∉ E j)
      (hx : projected P s L M B m φ j z = k j) :
      modelAt φ (arrivals J L M B 0) j z = b (offsets P s L M B m z) j := by
    rw [projected_eq hL (hu hj),path,ha.exact_sample _ (hu hj) z hz m,map_add,
      atTime_project] at hx
    exact eq_sub_of_add_eq hx
  refine comparison_moment he (D.gaussian G hl hq ht).toKernel hh.measU hh.moment
    (fun _ _ ↦ Measurable.of_discrete) hL (D.data i).sample.scale.log_length
    (D.samples i).cutoff ht hT hd hc (fun _ _ ↦ MeasurableSet.of_discrete) ?_ q
  intro j hj
  have hj' := (mem_sdiff.mp hj).1
  refine ha.large j ⟨by exact_mod_cast (mem_Icc.mp hj').1,hu hj⟩ ?_
  exact le_of_not_gt (fun h ↦ (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hj',h⟩))

omit [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ] [Fintype κ]
    [Fintype I] [∀ i, Fintype (J i)] [Nonempty I] in
theorem ratio_eq (hL : 0 < L) (ht : (T:ℝ) ≤ M) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (k : ℕ → κ → ℤ)
    (d : ℕ) (z : ∀ i, Source J L M B i) :
    Occupation.ratio d (projected P s L M B m φ) k T z =
      Occupation.ratio d (path P s L B m φ) k T (integers z) := by
  rw [Occupation.ratio,Occupation.ratio]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [point,point,projected_eq hL ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans ht)]

def sampleMoment (E : Finset (I → ℕ)) (Y : ℕ → (I → ℕ) → κ → ℤ) (k : ℕ → κ → ℤ)
    (q T : ℕ) := (∑ x ∈ E, Occupation.ratio (Fintype.card κ) Y k T x ^ q) / E.card

omit [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ] [Nonempty I] in
theorem Coupling.sample_moment (hL : 0 < L) (ht : (T:ℝ) ≤ M) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (k : ℕ → κ → ℤ) (q : ℕ) :
    (∫ z, Occupation.ratio (Fintype.card κ) (projected P s L M B m φ) k T z ^ q ∂G.measure) =
      sampleMoment (cells P s v₀ N L M) (path P s L B m φ) k q T := by
  simp_rw [ratio_eq hL ht]
  exact G.uniform.mean_real (fun x ↦ Occupation.ratio (Fintype.card κ) (path P s L B m φ) k T x ^ q)

include hφ hd in
/-- The arithmetic half of (visitmoment), simultaneously for every order and target. -/
theorem visit_moment (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ (Q : ℕ → ℝ) (M₀ : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → M₀ ≤ M →
      ∀ {T : ℕ}, 0 < T → (T:ℝ) ≤ M → ∀ (m : ∀ i, J i → Bool) (k : ℕ → κ → ℤ) (q : ℕ),
      sampleMoment (cells P s v₀ N L M) (path P s L B m φ) k q T ≤ Q q := by
  obtain ⟨c,M₀,hc⟩ := prepare hP hH hσ hB
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  obtain ⟨R,hq⟩ := poisson_bounds hφ (ceiling P) (2 * allowance P c)
  refine ⟨countPrice J c σ B R,M₀,?_⟩
  filter_upwards [hc] with L h
  intro s v₀ N M hu ht T hT ht' m k q
  have D' := h hu ht
  obtain ⟨G'⟩ := D'.coupling
  rw [← G'.sample_moment (zero_lt_one.trans_le D'.length) ht']
  exact D'.ratio_estimate G' hl hd hq ht' hT m k q

end Blocks

end
end
end PolynomialVisits
