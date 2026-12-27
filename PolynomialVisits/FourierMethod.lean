module

public import PolynomialVisits.FourierBounds
public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A method of moments with factorial growth via finite frequency steps -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {μ : Measure ℝ} {q n : ℕ} {u t v B : ℝ}
variable {α : Type*} {l : Filter α} {ν : α → Measure ℝ}

def AtFrequency (ν : α → Measure ℝ) (μ : Measure ℝ) (l : Filter α) (t : ℝ) :=
  ∀ q, Tendsto (fun z ↦ jet (ν z) t q) l (𝓝 (jet μ t q))

theorem frequency_zero (h : ∀ q, Tendsto (fun z ↦ power (ν z) q) l (𝓝 (power μ q))) :
    AtFrequency ν μ l 0 := by
  intro q
  simp_rw [jet_zero]
  exact (Complex.continuous_ofReal.tendsto _).comp (h q)

theorem frequency_add (hi : ∀ᶠ z in l, FinitePowers (ν z)) (hm : FinitePowers μ)
    (hb : 0 ≤ B) (hν : ∀ q, ∀ᶠ z in l, absPower (ν z) q ≤ cap B q)
    (hμ : ∀ q, absPower μ q ≤ cap B q) (ht : AtFrequency ν μ l t)
    (hu : 8 * B * |u| ≤ 1/2) : AtFrequency ν μ l (t+u) := by
  intro q
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (4 * q.factorial * (2*B)^q)
  rw [mul_zero] at hp
  obtain ⟨n,hn⟩ := (hp.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).exists
  have hh : Tendsto (fun z ↦ polyJet (ν z) t u q n) l (𝓝 (polyJet μ t u q n)) :=
    tendsto_finsetSum _ fun m _ ↦ (ht (q+m)).const_mul _
  filter_upwards [hi,hν (q+n),(Metric.tendsto_nhds.mp hh) (ε/3) (by positivity)]
    with z hz hc he
  have h₁ := (jet_estimate hz hb hu t hc).trans_lt hn
  have h₂ := (jet_estimate hm hb hu t (hμ (q+n))).trans_lt hn
  have h₃ := dist_triangle (jet (ν z) (t+u) q) (polyJet (ν z) t u q n) (jet μ (t+u) q)
  have h₄ := dist_triangle (polyJet (ν z) t u q n) (polyJet μ t u q n) (jet μ (t+u) q)
  rw [← dist_eq_norm] at h₁ h₂
  rw [dist_comm] at h₂
  linarith

theorem frequency_all (hi : ∀ᶠ z in l, FinitePowers (ν z)) (hm : FinitePowers μ)
    (hb : 0 ≤ B) (hν : ∀ q, ∀ᶠ z in l, absPower (ν z) q ≤ cap B q)
    (hμ : ∀ q, absPower μ q ≤ cap B q)
    (h : ∀ q, Tendsto (fun z ↦ power (ν z) q) l (𝓝 (power μ q))) (t : ℝ) :
    AtFrequency ν μ l t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (16 * B * |t|)
  have hp : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let u := t/n
  have hu : 8 * B * |u| ≤ 1/2 := by
    dsimp only [u]
    rw [abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp]
    linarith
  have hh (m : ℕ) : AtFrequency ν μ l (m*u) := by
    induction m with
    | zero => simpa using frequency_zero h
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact frequency_add hi hm hb hν hμ ih hu
  simpa only [u,mul_div_cancel₀ _ hp.ne'] using hh n

theorem jet_char (μ : Measure ℝ) (t : ℝ) : jet μ t 0 = charFun μ t := by
  simp [jet,mode,phase,charFun_apply_real]

theorem method_of_moments {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hi : ∀ᶠ n in atTop, FinitePowers (P n)) (hm : FinitePowers Q)
    (hb : 0 ≤ B) (hν : ∀ q, ∀ᶠ n in atTop, absPower (P n) q ≤ cap B q)
    (hμ : ∀ q, absPower Q q ≤ cap B q)
    (h : ∀ q, Tendsto (fun n ↦ power (P n) q) atTop (𝓝 (power Q q))) :
    Tendsto P atTop (𝓝 Q) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t ↦ ?_
  simpa only [jet_char] using frequency_all hi hm hb hν hμ h t 0

/-- Only the limiting moments require a growth bound for nonnegative variables. -/
theorem positive_moments {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hi : ∀ᶠ n in atTop, FinitePowers (P n)) (hm : FinitePowers Q)
    (hp : ∀ᶠ n in atTop, Positive (P n)) (hp' : Positive Q)
    (hb : 0 < B) (hc : ∀ q : ℕ, power Q q ≤ q.factorial * B^q)
    (h : ∀ q, Tendsto (fun n ↦ power (P n) q) atTop (𝓝 (power Q q))) :
    Tendsto P atTop (𝓝 Q) := by
  have hh (q : ℕ) : power Q q < cap B q := by
    unfold cap
    rw [mul_assoc]
    exact (hc q).trans_lt (by linarith [show (0:ℝ) < q.factorial * B^q by positivity])
  refine method_of_moments hi hm hb.le ?_ (fun q ↦ by rw [hp'.absPower_eq]; exact (hh q).le) h
  intro q
  filter_upwards [hp,(h q).eventually (gt_mem_nhds (hh q))] with n hn he
  rw [hn.absPower_eq]
  exact he.le

end Occupation

end
end
end PolynomialVisits
