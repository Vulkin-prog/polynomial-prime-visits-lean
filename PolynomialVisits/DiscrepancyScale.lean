module

public import PolynomialVisits.ListDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the full valuation discrepancy at a sieve scale -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}

theorem Matched.support (R : Matched P s E W) (z : ℕ × (W → ι → ℕ))
    (hz : R.plan.law z ≠ 0) : z.1 ∈ E := by
  have he := ((R.plan.row z.1).summable.le_tsum z.2
    (fun b _ ↦ R.plan.pos z.1 b)).trans_eq (R.plan.row z.1).tsum_eq
  rw [R.full.1,sub_zero] at he
  by_contra hc
  rw [uniform,flag,ite_eq_right hc,zero_div] at he
  exact hz (he.antisymm (R.plan.pos z.1 z.2))

theorem Matched.union (R : Matched P s E W) {H K F : ℕ × (W → ι → ℕ) → Prop}
    (h : ∀ z, z.1 ∈ E → F z → H z ∨ K z) :
    prob R.plan.law F ≤ prob R.plan.law H + prob R.plan.law K := by
  refine hasSum_le (fun z ↦ ?_) (R.weight.event F)
    ((R.weight.event H).add (R.weight.event K))
  by_cases hz : R.plan.law z = 0
  · simp [part,hz]
  by_cases hf : F z
  · rw [part,ite_eq_left hf]
    rcases h z (R.support z hz) hf with h₁|h₁
    · exact le_add_of_le_of_nonneg (by simp [part,h₁]) ((R.weight.part K).pos z)
    exact le_add_of_nonneg_of_le ((R.weight.part H).pos z) (by simp [part,h₁])
  rw [part,ite_eq_right hf]
  exact add_nonneg ((R.weight.part H).pos z) ((R.weight.part K).pos z)

def offHeight (L M B u : ℝ) (a : observed L M B → ι → ℕ) :=
  height (project (show above L M B u ⊆ observed L M B from sdiff_subset) a)

theorem loss_anti_rate (hu : 1 ≤ u₀)
    (he : c ≤ γ) : loss γ u₀ ≤ loss c u₀ := by
  have hw := log_nonneg (show 1 ≤ 2+u₀ by linarith)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by linarith)) hw))

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hb : 1 ≤ B)
include H hv hb

theorem Prescription.scale_mismatch
    (hu : sieveThreshold C (σ/2000) ≤ u₀) (hl : u₀ ≤ sieveParam L M)
    (hg : (64*C*(8*B+12))^2 ≤ u₀) :
    prob R.plan.law (fun z ↦ price ι B * u₀ ≤ discrepancy P s z) ≤
      46 * loss (min (σ/2000) (1/8)) u₀ := by
  have h := (H.rescale hu hl).regime
  have hs : band L M u₀ ⊆ observed L M B := band_subset h.length.le hb h.size
  have ht := H.band_mismatch R hs hu hl
  have he : prob R.plan.law (fun z ↦ u₀ < offHeight L M B u₀ z.2) ≤ loss (1/8) u₀ := by
    let F (a : (above L M B u₀) → ι → ℕ) := u₀ < height a
    have hh : above L M B u₀ ⊆ observed L M B := sdiff_subset
    exact (R.second (fun a ↦ F (project hh a))).trans_le
      ((H.scale.roots.sub_event R.prime hh s F).trans_le
        (H.scale.roots.above_tail h hb hg s))
  refine (R.union ?_).trans ((add_le_add ht he).trans ?_)
  · intro z hz hD
    by_cases h₁ : disagree P s hs z
    · exact Or.inl h₁
    exact Or.inr (lt_of_not_ge fun hu' ↦
      hD.not_gt (hv.distance_bound hs h.length h.pos z hz h₁ hu'))
  linarith [loss_anti_rate h.size (min_le_left (σ/2000) (1/8)),
    loss_anti_rate h.size (min_le_right (σ/2000) (1/8))]

end
end
end PolynomialVisits.Valuations
