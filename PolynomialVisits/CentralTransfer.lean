module

public import PolynomialVisits.OuterDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Applying the projected error bound on the central box -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}
variable {C D B E P K : ℝ} {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}
  {Y : Type*} [AddCommGroup Y] {φ : (ι → ℤ) →+ Y} {W : ℕ → ℝ}
variable {u : ℕ → ι → ℝ≥0} {i : ι} {x : ι → ℤ}
  {a b : ℕ → (ι → ℤ) → ℂ}
variable {v : ℕ → ι → ℤ} {l : ℕ → (ι → ℤ) → ℂ} {F₄ G : ℝ}
variable (H : Joint μ r N U Z L M h J δ B C D) (A : Atoms μ r Z J φ W P K)
  (V : NearRates r u J δ E)
variable (I : SteinInputs μ r u Z J φ W K F₄)

def centralPrice (d : ℕ) (δ B C D P K G : ℝ) :=
  projectionConstant K (2 * localFactor δ B * (P+K)) G
    (√(2 * localFactor δ B) * tailConstant d C δ B D)

def clipped (r : ι → ℕ → ℝ≥0) (δ : ℝ) (v : ℕ → ι → ℤ) (l f : ℕ → (ι → ℤ) → ℂ)
    (j : ℕ) := centralPart (fun i ↦ r i j) δ j (difference (v j) (l j) (f j))

theorem variation_self {X : Type*} {g : X → ℂ} (hg : Summable g) :
    Variation g (∑' x, ‖g x‖) := fun T ↦ hg.norm.sum_le_tsum T fun _ _ ↦ norm_nonneg _

include H V in
omit [IsProbabilityMeasure μ] in
theorem Joint.clipped_rare
    (hl : ∀ j ∈ J, Controlled (fun i ↦ r i j) j δ B (l j))
    (hv : ∀ j ∈ J, length₁ (v j) ≤ 1) (hb : ∀ j ∈ J, Summable (b j))
    (hd : ∑ j ∈ J, √(∑' x, ‖b j x‖) ≤ tailConstant (Fintype.card ι) C δ B D) :
    (∀ j ∈ J, Summable (clipped r δ v l b j)) ∧
    ∑ j ∈ J, √(∑' x, ‖clipped r δ v l b j x‖) ≤
      √(2 * localFactor δ B) * tailConstant (Fintype.card ι) C δ B D := by
  have hh (j) (hj : j ∈ J) := central_variation (hl j hj) (hv j hj)
    (V.large j hj) H.radius H.pos (variation_self (hb j hj))
  refine ⟨fun j hj ↦ (hh j hj).summable, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sqrt_nonneg _))
  rw [mul_sum]
  have hδ := H.radius
  have hB := H.pos
  exact sum_le_sum fun j hj ↦ (sqrt_le_sqrt (hh j hj).bound).trans_eq
    (sqrt_mul (by unfold localFactor; positivity) _)

include H A V I in
theorem Joint.clipped_peak (hF : UnitTest μ F) (hj : j ∈ J)
    (hl : Controlled (fun i ↦ r i j) j δ B (l j)) (hv : length₁ (v j) ≤ 1) :
    Peak φ (W j) (clipped r δ v l (deviation μ Z u F) j) (2 * localFactor δ B * (P+K)) :=
  central_peak hl hv (V.large j hj) H.radius H.pos (A.pw j hj)
    (envelope_total (I.prob j hj) (I.positive j hj) (u j)).summable
    (envelope_peak (I.prob j hj) (I.positive j hj) (H.measZ j hj) (A.actual j hj) (I.ref j hj))
    (deviation_bound hF (H.measZ j hj) u)

include H A V I in
theorem Joint.clipped_cost (hF : UnitTest μ F)
    (hl : ∀ j ∈ J, Controlled (fun i ↦ r i j) j δ B (l j))
    (hv : ∀ j ∈ J, length₁ (v j) ≤ 1)
    (he : ∀ j ∈ J, ∀ x, deviation μ Z u F j x = a j x + b j x)
    (ha : ∑ j ∈ J, innerError r δ j (difference (v j) (l j) (a j)) ≤ G)
    (hb : ∀ j ∈ J, Summable (b j))
    (hd : ∑ j ∈ J, √(∑' x, ‖b j x‖) ≤ tailConstant (Fintype.card ι) C δ B D) :
    ∑ j ∈ J, lawCost (W j) (pushMass φ (clipped r δ v l (deviation μ Z u F) j)) ≤
      centralPrice (Fintype.card ι) δ B C D P K G := by
  have hδ := H.radius
  have hB := H.pos
  have hm := A.pa
  have hq := A.pq
  have he' (j) (hj : j ∈ J) (x) : clipped r δ v l (deviation μ Z u F) j x =
      clipped r δ v l a j x + clipped r δ v l b j x := by
    by_cases hx : x ∈ centralBox (fun i ↦ r i j) δ j
    · simp only [clipped,centralPart,Set.indicator_of_mem (Finset.mem_coe.mpr hx),
        difference,he j hj]
      ring
    · simp [clipped,centralPart,hx]
  have hs (j) (hj : j ∈ J) : centralBox (fun i ↦ r i j) δ j ⊆ box (fun i ↦ r i j) (δ*j) :=
    box_mono (by linarith [V.large j hj])
  have hg (j) (_ : j ∈ J) :
      errorSq (centralBox (fun i ↦ r i j) δ j) (qMass (fun i ↦ r i j)) (clipped r δ v l a j) =
      innerError r δ j (difference (v j) (l j) (a j)) := by
    exact errorSq_congr fun _ hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) _
  obtain ⟨hb', hd'⟩ := H.clipped_rare V hl hv hb hd
  refine projected_cost (φ := fun _ ↦ φ) (p := fun j ↦ qMass (fun i ↦ r i j))
    (T := fun j ↦ centralBox (fun i ↦ r i j) δ j) A.pw hq
    (show 0 ≤ 2 * localFactor δ B * (P+K) by unfold localFactor; positivity)
    (fun _ _ ↦ qMass_nonneg _) (fun _ _ ↦ qMass_sum _) ?_ he' ?_ hb' A.poisson
    (fun j hj ↦ (H.clipped_peak A V I hF hj (hl j hj) (hv j hj)).2)
    ((sum_congr rfl hg).le.trans ha) hd'
  · exact fun j hj x hx ↦ qMass_box (H.positive hj) (H.small j (H.times hj)) x (hs j hj hx)
  · exact fun _ _ _ hx ↦ Set.indicator_of_notMem hx _

end
end
end PolynomialVisits
