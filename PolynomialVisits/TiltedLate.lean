module

public import PolynomialVisits.TiltedSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the late tail in any prescribed one-sided range of projected values -/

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

variable {u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {v : ℕ → ι → ℕ} {x : ℝ}
variable {A H₀ D₀ F J : ℝ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (G : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hf : RateError P B F) (hd : Carrier P s d)
    (ha : 0 ≤ A) (hr : log d ≤ A*L)
    (hz : 3/2 ≤ cutAt (exp L) M) (hu : u₀ ≤ 2*t^2)
    (h₀ : onset ι J A B F ≤ t) (hφ : Lifts φ l) (ht : t ≤ M)
    (h₁ : sieveThreshold J (σ/2000) ≤ u₀) (h₂ : u₀ ≤ sieveParam L M)
    (hg : (64*J*(8*B+12))^2 ≤ u₀)
    (hT : band L M u₀ ⊆ observed L M B)


variable (hI : Inside L t m θ R δ) (hj : C ≤ J)
  (hJ : tiltCost C R (ratioCap δ) ≤ 4*J) (hγ : 2 * rankin u₀ L ≤ δ)
variable (ht₀ : sieveThreshold J (σ/2000) ≤ t^2)
  (hx : 0 ≤ x) (hx' : x ≤ t^2)
  (hδ : ∀ u : ℝ, 1 ≤ u → u ≤ t^2 → 2 * rankin u L ≤ δ)

include H hI in
omit [DecidableEq ι] in
theorem Prescription.active_lower (hb : 1 ≤ B) (ht' : 1 ≤ t) (htM : t ≤ M) :
    -(baseCost C R * C * (8*B+12) * t) ≤
      cumulant P s L t m θ (observed L M B) := by
  have hL := H.regime.length
  have ha : observed L t B ⊆ observed L M B := by
    intro p hp
    obtain ⟨hp',hx,hy⟩ := mem_observed.mp hp
    exact mem_observed.mpr ⟨hp',(cutAt_anti (one_lt_exp_iff.mpr hL) htM).trans_lt hx,hy⟩
  have he : cumulant P s L t m θ (observed L M B \ observed L t B) = 0 := by
    refine sum_eq_zero fun p _ ↦ ?_
    obtain ⟨hp,hq⟩ := mem_sdiff.mp p.2
    obtain ⟨hp',_,hu⟩ := mem_observed.mp hp
    have hh : ¬cutAt (exp L) t < (p.val:ℝ) :=
      fun hw ↦ hq (mem_observed.mpr ⟨hp',hw,hu⟩)
    have hi : change P s p.val (primeBias L t m θ p.val) = exactMass P s p.val :=
      funext fun u ↦ by simp [change,primeBias,hh]
    rw [primeK,normalization,hi,(H.scale.roots.exact_law hp' s).tsum_eq,log_one]
  rw [cumulant_split ha,he,add_zero]
  refine le_trans ?_ (cumulant_lower H.scale.roots hI (fun _ hp ↦ (mem_observed.mp hp).1) s)
  rw [neg_le_neg_iff,mul_assoc (baseCost C R * C)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (baseCost_pos ..).le H.scale.roots.pos)
  exact (reciprocal_full hL hb (zero_le_one.trans ht')).trans
    (by nlinarith [mul_le_mul_of_nonneg_left ht' (by linarith : 0 ≤ B)])

def lateTilt (C R B D : ℝ) := D + baseCost C R * C * (8*B+12)

def lateCost (ι κ : Type*) [Fintype ι] [Fintype κ] (C R σ B D : ℝ) :=
  tailFactor ι C σ B *
    chargeCost (Fintype.card κ) (tailRate ι σ B) (lateTilt C R B D)

theorem lateCost_nonneg (ι κ : Type*) [Fintype ι] [Fintype κ] (C R : ℝ)
    (hs : 0 < σ) (hb : 1 ≤ B) (D : ℝ) : 0 ≤ lateCost ι κ C R σ B D :=
  mul_nonneg (le_trans (by norm_num) (tailFactor_ge ..))
    (chargeCost_nonneg (tailRate_pos ι hs hb) ..)

include H hv hf hz ht hI hx hx' in
omit [DecidableEq ι] [DecidableEq κ] in
theorem Prescription.tilted_late (κ : Type*) [Fintype κ] (h32 : 32 ≤ t)
    {D b : ℝ} (hD : 0 ≤ D) (hb : b ≤ D*t) :
    exp (b - cumulant P s L t m θ (observed L M B)) *
      (√t ^ Fintype.card κ * prob G.plan.law (fun z ↦ t^2 ≤ discrepancy P s z)) ≤
      lateCost ι κ C R σ B D * loss (tailRate ι σ B/4) x := by
  have he := H.dtail G hv hf.base (h32.trans ht) hz (sq_nonneg t)
    (by nlinarith : t^2 ≤ M^2)
  have hc := tailRate_pos ι H.scale.positive hf.base
  have hu : 0 ≤ tailFactor ι C σ B := le_trans (by norm_num) (tailFactor_ge ..)
  have hh : √t ≤ 2*(t^2)+1 := by
    refine le_trans (b := t) (le_of_sq_le_sq (by rw [sq_sqrt (by linarith)]; nlinarith)
      (by linarith)) (by nlinarith)
  have hn : 0 ≤ lateTilt C R B D := by
    have := H.scale.roots.pos
    have := baseCost_pos C R
    have := zero_le_one.trans hf.base
    unfold lateTilt
    positivity
  have hz' : exp (b - cumulant P s L t m θ (observed L M B)) ≤
      exp (lateTilt C R B D * t^2) := by
    have hl := H.active_lower hI hf.base (by linarith) ht
    rw [exp_le_exp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by nlinarith : t ≤ t^2) hn)
    unfold lateTilt
    linarith
  refine (mul_le_mul hz' (mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg _) hh _) he
    (G.weight.prob_nonneg _) (by positivity)) (mul_nonneg (by positivity)
    (G.weight.prob_nonneg _)) (exp_pos _).le).trans ?_
  rw [mul_left_comm _ (tailFactor ..), mul_left_comm _ (tailFactor ..),lateCost,mul_assoc]
  have hw := charge_loss hc hn hx hx' (Fintype.card κ)
  have hf' := le_of_lt (remainderRate_pos (half_pos hc))
  have ht' := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hf' (sq_nonneg t)))
  exact mul_le_mul_of_nonneg_left (hw.trans
    (mul_le_of_le_one_right (mul_nonneg (chargeCost_nonneg hc ..) (exp_pos _).le) ht')) hu

end Valuations

end
end
end PolynomialVisits
