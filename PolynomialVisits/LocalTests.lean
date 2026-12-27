module

public import PolynomialVisits.LocalEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximation of tilted local observables by their first occurrences -/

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

theorem compare_quotient {V X Z E c₀ : ℝ} (hd : 0 < D) (hv : 0 ≤ V) (hc : 0 ≤ c₀)
    (hy : 0 ≤ Y) (hz : 1/D ≤ Z) (hz' : |Z-1| ≤ V/p)
    (hg : |a| ≤ c₀*Y/p) (he : |X-a| ≤ E * Y * blemish d p) :
    |X/Z - a| ≤ D * (E + V*c₀) * Y * blemish d p := by
  have hp := Nat.cast_nonneg (α := ℝ) p
  have h₀ := (one_div_pos.mpr hd).trans_le hz
  have hh : |X-a*Z| ≤ (E + V*c₀) * Y * blemish d p := by
    rw [show X-a*Z = X-a-a*(Z-1) by ring,add_mul,add_mul]
    refine (abs_sub ..).trans (add_le_add he ?_)
    rw [abs_mul]
    refine (mul_le_mul hg hz' (abs_nonneg _) (by positivity)).trans ?_
    have hw : 1/(p:ℝ)^2 ≤ blemish d p :=
      le_add_of_nonneg_right (div_nonneg (flag_bounds _).1 hp)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ V*c₀*Y))
    exact le_of_eq (by ring)
  rw [show X/Z - a = (X-a*Z)/Z by field_simp,abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
  have hc' : 1 ≤ D*Z := by linarith [(div_le_iff₀ hd).mp hz]
  exact (hh.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hh) hc')).trans
    (le_of_eq (by ring))

def tiltedAmount (ι : Type*) [Fintype ι] (C R : ℝ) := Fintype.card ι * C * exp R

def testBound (ι : Type*) [Fintype ι] (C R δ : ℝ) (n : ℕ) :=
  baseCost C R * (testCost ι C R δ * buffer R δ n + driftFee C R δ * tiltedAmount ι C R)

theorem tiltedAmount_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (R : ℝ) :
    0 ≤ tiltedAmount ι C R := by unfold tiltedAmount; positivity

theorem driftFee_nonneg (hc : 0 ≤ C) (hδ : 0 < δ) (R : ℝ) :
    0 ≤ driftFee C R δ := add_nonneg hc (shellCost_nonneg hc (ratioCap_lt hδ) R)

theorem testBound_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (hδ : 0 < δ) (R : ℝ) (n : ℕ) :
    0 ≤ testBound ι C R δ n := mul_nonneg (baseCost_pos ..).le (add_nonneg
      (mul_nonneg (testCost_nonneg ι hc hδ R) ((exp_pos R).le.trans (buffer_le hδ R n)))
      (mul_nonneg (driftFee_nonneg hc hδ R) (tiltedAmount_nonneg ι hc R)))

def firstMean (P : ι → ℤ[X]) (p : ℕ) (θ : ι → ℝ) (f : (ι → ℕ) → ℝ) :=
  weightedRate P p (fun i ↦ exp (θ i) * f (firstHit i))

def localLaw (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ)
    (p : ℕ) := reweight P s p (primeBias L t m θ p)

include H hp₁ h in
theorem Inside.firstMean_bound (s : ι → ℤ) (hf : ∀ i, |f (firstHit i)| ≤ Y) :
    |firstMean P p θ f| ≤ tiltedAmount ι C R * Y / p := by
  rw [tiltedAmount,mul_assoc _ (exp R)]
  refine weightedRate_le H hp₁ s (fun i ↦ ?_)
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans ((coord_radius θ i).trans h.size)))
    (hf i) (abs_nonneg _) (exp_pos _).le

include H hp₁ h hot hd in
theorem Inside.local_test (hn : 0 < n) (hy : 0 ≤ Y)
    (hf : ∀ u, |f u| ≤ Y * (high u:ℝ)^n) :
    Summable (fun u ↦ localLaw P s L t m θ p u * f u) ∧
    |(∑' u, localLaw P s L t m θ p u * f u) - firstMean P p θ f| ≤
      testBound ι C R δ n * Y * blemish d p := by
  have he := h.unscaled_test H hp₁ hot hd hn hy hf
  have hh := h.firstMean_bound H hp₁ s (f := f) (Y := Y) (fun i ↦ by
    simpa only [high_firstHit,Nat.cast_one,one_pow,mul_one] using hf (firstHit i))
  have hz := h.local_base H hp₁ s
  simp only [localLaw,reweight,div_mul_eq_mul_div,tsum_div_const]
  refine ⟨he.1.div_const _,compare_quotient (baseCost_pos ..)
    (driftFee_nonneg H.pos h.slack R) (tiltedAmount_nonneg ι H.pos R)
      hy hz.1 hz.2 hh ?_⟩
  rw [mul_assoc (testCost ..) (buffer ..)]
  exact he.2

end Valuations

end
end
end PolynomialVisits
