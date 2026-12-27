module

public import PolynomialVisits.SliceCharacter
public import PolynomialVisits.PoolDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Constructing the independent-prime comparison from the arithmetic data -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

variable {τ w₀ d₀ C₀ : ℝ} {costs : I → ℝ} {T : Finset ℕ}
    {l : κ → (Σ i, J i) → ℤ}

def rowPrice (c : Constants I) (B A : ℝ) (i : I) :=
  202 + 8*|B| + 2*|c.rates i| + 2*|c.carriers i| + |A|

def poolClock (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (B A : ℝ) :=
  1 + ∑ i, |poolTime (J i) (c.roots i) (rowPrice c B A i)|

def Covered (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (T : Finset ℕ) (A : ℝ) :=
  ∀ i, ∃ d : ℕ, Carrier (P i) (s i) d ∧ ∑ p ∈ T with p ∣ d, (p:ℝ)⁻¹ ≤ A

section
omit [DecidableEq I] [∀ i, DecidableEq (J i)]

omit [Fintype I] [∀ i, Fintype (J i)] in
theorem Covered.narrow {W : Finset ℕ} (h : Covered P s W A) (he : T ⊆ W) :
    Covered P s T A := by
  intro i
  obtain ⟨d,hd,h₀⟩ := h i
  exact ⟨d,hd,le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ he)
    (fun _ _ _ ↦ by positivity)) h₀⟩

theorem poolClock_one (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (B A : ℝ) :
    1 ≤ poolClock J c B A := le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem rowTime (ht : poolClock J c B A ≤ τ) (i : I) :
    poolTime (J i) (c.roots i) (rowPrice c B A i) ≤ τ := by
  refine le_trans (le_abs_self _) (le_trans ?_ ht)
  exact (single_le_sum (f := fun i ↦ |poolTime (J i) (c.roots i) (rowPrice c B A i)|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

omit [Fintype I] in
theorem rowPrice_bounds (c : Constants I) (B A : ℝ) (i : I) :
    0 ≤ rowPrice c B A i ∧ 8*B+12 ≤ rowPrice c B A i ∧ 12 ≤ rowPrice c B A i ∧
      c.rates i ≤ rowPrice c B A i ∧ 2*c.rates i ≤ rowPrice c B A i ∧
      2 + A ≤ rowPrice c B A i ∧ 202 + 2*c.carriers i ≤ rowPrice c B A i := by
  unfold rowPrice
  have ha := abs_nonneg A
  have hb := abs_nonneg B
  have hc := abs_nonneg (c.carriers i)
  have hf := abs_nonneg (c.rates i)
  refine ⟨by linarith, by linarith [le_abs_self B], by linarith,
    by linarith [le_abs_self (c.rates i)], by linarith [le_abs_self (c.rates i)],
    by linarith [le_abs_self A], by linarith [le_abs_self (c.carriers i)]⟩

include D in
omit [Fintype I] in
theorem Prepared.rate_error (ht : 1 ≤ t) (ht' : t ≤ M) (i : I) (j : J i) :
    |intensity (P i) (observed L t B) j - multiplicity (P i) j * t| ≤ c.rates i := by
  have he := one_lt_exp_iff.mpr (zero_lt_one.trans_le D.length)
  rw [intensity_eq]
  exact ((D.data i).rates.approx he ht ((D.samples i).cutoff.trans (cutAt_anti he ht'))).close j

include D in
theorem Prepared.full_pool (ht : poolClock J c B A ≤ t) (ht' : t ≤ M)
    (hI : Inside L t (joinBlocks m) θ R δ) (hw : 1 ≤ w₀) (hw' : w₀ ≤ driftScale t)
    (hc : ∀ i, ∃ d : ℕ, Carrier (P i) (s i) d ∧
      2 + (∑ p ∈ observed L t B with p ∣ d, (p:ℝ)⁻¹) ≤ rowPrice c B A i*w₀) :
    Pools P s L t m θ (observed L t B) c R δ t (rowPrice c B A) w₀ := by
  have hτ := (poolClock_one ..).trans ht
  have hL := zero_lt_one.trans_le D.length
  have hp : ∀ p ∈ observed L t B, p.Prime := fun p h ↦ (mem_observed.mp h).1
  have hb : ∀ i j, 1 ≤ multiplicity (P i) j := fun i ↦ (D.data i).rates.family.positive
  refine ⟨hb,fun i ↦ ?_⟩
  obtain ⟨d,hd,h₀⟩ := hc i
  obtain ⟨hd₁,hd₂,_,hd₄,_⟩ := rowPrice_bounds c B A i
  refine (D.data i).sample.scale.roots.make_pool hp (part_inside hI i) hd
    (fun _ h ↦ (mem_observed.mp h).2.1) hd₁ (rowTime ht i) hw hw'
    ((blemish_sum hp d).trans h₀) ?_ (hb i) (fun j ↦ (D.rate_error hτ ht' i j).trans hd₄)
  refine (reciprocal_full hL D.base (zero_le_one.trans hτ)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hd₂ (zero_le_one.trans hτ)))
  nlinarith [D.base]

end

section
omit [DecidableEq I] [∀ i, DecidableEq (J i)]

include D in
theorem Prepared.saddle_pool (ht : poolClock J c B 0 ≤ t) (ht' : t ≤ M)
    (hI : Inside L t (joinBlocks m) θ R δ) :
    Pools P s L t m θ (observed L t B) c R δ t (rowPrice c B 0) (driftScale t) := by
  have hτ := (poolClock_one ..).trans ht
  have hL := zero_lt_one.trans_le D.length
  have he := one_lt_exp_iff.mpr hL
  refine D.full_pool ht ht' hI (driftScale_one hτ) le_rfl fun i ↦ ?_
  obtain ⟨d,hd,hu⟩ := (D.data i).carrier
  have hx := (D.samples i).cutoff.trans (cutAt_anti he ht')
  refine ⟨d,hd,le_trans (add_le_add_right
    (bad_above_cutoff hd.1 (D.data i).sample.scale.log_length hL hu (zero_le_one.trans hτ) hx
      (T := observed L t B) (fun _ h ↦ (mem_observed.mp h).1)
        (fun _ h ↦ (mem_observed.mp h).2.1)) 2) ?_⟩
  have h₀ := D.constants i
  have hl := log_nonneg (by linarith : 1 ≤ 2+t)
  have hc := div_le_self (by positivity : 0 ≤ 2 * c.carriers i) D.length
  obtain ⟨_,_,_,_,_,_,h₁⟩ := rowPrice_bounds c B 0 i
  unfold driftScale
  nlinarith [mul_le_mul_of_nonneg_right h₁ hl]

include D in
theorem Prepared.covered_pool (ht : poolClock J c B A ≤ t) (ht' : t ≤ M)
    (hI : Inside L t (joinBlocks m) θ R δ) (hC : Covered P s (observed L t B) A) :
    Pools P s L t m θ (observed L t B) c R δ t (rowPrice c B A) 1 := by
  refine D.full_pool ht ht' hI le_rfl (driftScale_one ((poolClock_one ..).trans ht)) fun i ↦ ?_
  obtain ⟨d,hd,h₀⟩ := hC i
  obtain ⟨_,_,_,_,_,hc,_⟩ := rowPrice_bounds c B A i
  exact ⟨d,hd,by rw [mul_one]; linarith⟩

include D in
theorem Prepared.increment_pool {u : ℝ} (hu : 1 ≤ u) (ht : poolClock J c B A ≤ t-u)
    (ht' : t ≤ M) (hI : Inside L t (joinBlocks m) θ R δ)
    (hC : Covered P s (observed L t B \ observed L u B) A) :
    Pools P s L t m θ (observed L t B \ observed L u B) c R δ (t-u) (rowPrice c B A) 1 := by
  have hτ := (poolClock_one ..).trans ht
  have hut : u ≤ t := by linarith
  have hL := zero_lt_one.trans_le D.length
  have hp : ∀ p ∈ observed L t B \ observed L u B, p.Prime :=
    fun p h ↦ (mem_observed.mp (mem_sdiff.mp h).1).1
  have hb : ∀ i j, 1 ≤ multiplicity (P i) j := fun i ↦ (D.data i).rates.family.positive
  refine ⟨hb,fun i ↦ ?_⟩
  obtain ⟨d,hd,he⟩ := hC i
  obtain ⟨hd₁,_,hd₃,_,hd₅,hc,_⟩ := rowPrice_bounds c B A i
  refine (D.data i).sample.scale.roots.make_pool hp (part_inside hI i) hd
    (fun _ h ↦ (mem_observed.mp (mem_sdiff.mp h).1).2.1) hd₁ (rowTime ht i)
    le_rfl (driftScale_one hτ) ?_ ?_ (hb i) (fun j ↦ ?_)
  · rw [mul_one]
    exact (blemish_sum hp d).trans ((add_le_add_right he 2).trans hc)
  · refine (interval_reciprocal hL hut B).trans ?_
    nlinarith
  · have h₁ := D.rate_error (hu.trans hut) ht' i j
    have h₂ := D.rate_error hu (hut.trans ht') i j
    rw [intensity_sum] at h₁ h₂
    rw [intensity_sum,sum_sdiff_eq_sub (observed_mono hL hut)]
    have hh := abs_le.mp h₁
    have hh' := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end Blocks

end
end
end PolynomialVisits
