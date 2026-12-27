module

public import PolynomialVisits.PrimePool
public import PolynomialVisits.CumulantBound
public import PolynomialVisits.PrimeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform time thresholds for a full range or a difference of two ranges -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {E : Finset ℕ} {v : ℕ → ι → ℕ} {z : ℕ}
  {e b : T → ℕ} (hp : ∀ p ∈ T, p.Prime)

variable (H : RootLimit P C) (h : Inside L t m θ R δ) (hp₁ : p.Prime)
  (hot : cutAt (exp L) t < (p:ℝ)) (hd : Carrier P s d)
  {ξ : ι → ℝ} {Y U D : ℝ} {f : (ι → ℕ) → ℝ}

variable {τ B₁ y : ℝ} (G : Pool P s L t m θ T C R δ τ D w)


def driftScale (τ : ℝ) := 1 + log (2+τ)

theorem driftScale_one (ht : 1 ≤ τ) : 1 ≤ driftScale τ :=
  le_add_of_nonneg_right (log_nonneg (by linarith))

theorem driftScale_square (ht : 1 ≤ τ) : driftScale τ ^ 2 ≤ 50 * √τ := by
  have ht' := zero_lt_one.trans_le ht
  have hu : 0 < 2+τ := by positivity
  have h₁ := log_le_sub_one_of_pos (sqrt_pos_of_pos (sqrt_pos_of_pos hu))
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hu.le] at h₁
  have h₂ : driftScale τ ≤ 5 * √√(2+τ) := by
    unfold driftScale
    linarith [sqrt_nonneg (√(2+τ))]
  have h₃ : √(2+τ) ≤ 2*√τ := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,sq_sqrt ht'.le]; linarith⟩
  refine (pow_le_pow_left₀ (zero_le_one.trans (driftScale_one ht)) h₂ 2).trans ?_
  rw [mul_pow,sq_sqrt (sqrt_nonneg _)]
  linarith

def poolTime (ι : Type*) [Fintype ι] (C D : ℝ) :=
  max 1 ((100*(D+primeLoss ι C*D))^2)

theorem pool_time (hC : 0 ≤ C) (hD : 0 ≤ D) (ht : poolTime ι C D ≤ τ)
    (hw : 1 ≤ w) (hw' : w ≤ driftScale τ) :
    D + primeLoss ι C * (D*w) ≤ τ/2 := by
  unfold poolTime at ht
  obtain ⟨ht',ht''⟩ := max_le_iff.mp ht
  have he : 0 ≤ primeLoss ι C := by unfold primeLoss; positivity
  have hw₁ : w ≤ 50 * √τ := calc
    w ≤ driftScale τ := hw'
    _ ≤ driftScale τ^2 := by nlinarith [driftScale_one ht']
    _ ≤ _ := driftScale_square ht'
  have hu : 100*(D+primeLoss ι C*D) ≤ √τ :=
    le_sqrt_of_sq_le ht''
  nlinarith [mul_le_mul_of_nonneg_left hw₁ (by positivity : 0 ≤ D+primeLoss ι C*D),
    mul_le_mul_of_nonneg_right hu (sqrt_nonneg τ),sq_sqrt (zero_le_one.trans ht')]

include H h hp hd in
theorem RootLimit.make_pool (ha : ∀ p ∈ T, cutAt (exp L) t < (p:ℝ))
    (hD : 0 ≤ D) (ht : poolTime ι C D ≤ τ) (hw : 1 ≤ w) (hw' : w ≤ driftScale τ)
    (he : ∑ p ∈ T, blemish d p ≤ D*w) (hc : ∑ p ∈ T, (p:ℝ)⁻¹ ≤ D*τ)
    (hb : ∀ i, 1 ≤ multiplicity P i)
    (hi : ∀ i, |intensity P T i - multiplicity P i * τ| ≤ D) :
    Pool P s L t m θ T C R δ τ D w := by
  have hτ : 1 ≤ τ := (le_max_left _ _).trans ht
  refine ⟨H,h,hp,ha,hτ,hw,hD,⟨d,hd,he⟩,hc,hi,fun i ↦ ?_⟩
  have hv := H.summed_spike hd hp i
  have hc' := H.pos
  have hp' : 0 ≤ primeLoss ι C := by unfold primeLoss; positivity
  have hj := mul_le_mul_of_nonneg_right (hb i) (zero_le_one.trans hτ)
  linarith [(abs_le.mp (hi i)).1,pool_time H.pos hD ht hw hw',
    mul_le_mul_of_nonneg_left he hp']

omit [Fintype ι] in
theorem interval_reciprocal {u : ℝ} (hl : 0 < L) (hu : u ≤ t) (B : ℝ) :
    ∑ p ∈ observed L t B \ observed L u B, (p:ℝ)⁻¹ ≤ 8*(t-u)+4 := by
  refine reciprocal_interval (h := L / exp t) (H := L / exp u) (by positivity) (by positivity)
    (sub_nonneg.mpr hu) ?_ (fun _ hp ↦ (mem_observed.mp (mem_sdiff.mp hp).1).1) ?_
  · rw [log_div hl.ne' (exp_pos _).ne',log_div hl.ne' (exp_pos _).ne',log_exp,log_exp]
    linarith
  intro p h₁
  obtain ⟨hp,hq⟩ := mem_sdiff.mp h₁
  obtain ⟨ha,hc,hd⟩ := mem_observed.mp hp
  have hn : (p:ℝ) ≤ cutAt (exp L) u :=
    le_of_not_gt fun hw ↦ hq (mem_observed.mpr ⟨ha,hw,hd⟩)
  rw [←log_cut,←log_cut]
  exact ⟨log_lt_log (by unfold cutAt; positivity) hc,log_le_log (by exact_mod_cast ha.pos) hn⟩

end Valuations

end
end
end PolynomialVisits
