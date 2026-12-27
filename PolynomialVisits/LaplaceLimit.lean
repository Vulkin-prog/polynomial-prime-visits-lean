module

public import PolynomialVisits.NegativeSeries
public import PolynomialVisits.TightFamilies
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analytic continuation of a Laplace limit under only moment bounds -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {α : Type*} {l : Filter α} {P : α → ProbabilityMeasure ℝ} {μ : Measure ℝ}
    {B z x : ℝ} {q : ℕ}
variable {d : ℕ → ℝ}

structure MomentArray (l : Filter α) (P : α → ProbabilityMeasure ℝ) (d : ℕ → ℝ) : Prop where
  integrable : ∀ᶠ u in l, FinitePowers (P u)
  positive : ∀ᶠ u in l, Positive (P u)
  moments : ∀ q : ℕ, Tendsto (fun u ↦ power (P u) q) l (𝓝 ((q.factorial:ℝ) * d q))

theorem MomentArray.absolute (h : MomentArray l P d) (q : ℕ) :
    Tendsto (fun u ↦ absPower (P u) q) l (𝓝 ((q.factorial:ℝ) * d q)) :=
  (h.moments q).congr' (h.positive.mono fun _ hu ↦ (hu.absPower_eq q).symm)

theorem MomentArray.trunc (h : MomentArray l P d) (z : ℝ) (n : ℕ) :
    Tendsto (fun u ↦ laplacePoly (P u) z n) l (𝓝 (∑ q ∈ range n, z^q * d q)) := by
  refine tendsto_finsetSum _ fun q _ ↦ ?_
  have he := (h.absolute q).const_mul (z^q / q.factorial)
  rwa [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at he

theorem MomentArray.laplace_small (h : MomentArray l P d) (hb : 0 ≤ B)
    (hd : ∀ q, ‖d q‖ ≤ B^q) (hz : z ≤ 0) (hs : 4*‖z‖ * B < 1)
    {r : ℝ} (hr : HasSum (fun q ↦ z^q * d q) r) :
    Tendsto (fun u ↦ laplace (P u) z) l (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hs).const_mul 2
  rw [mul_zero] at hp
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨n,hn,hn'⟩ := ((hp.eventually (gt_mem_nhds hε')).and
    (Metric.tendsto_nhds.mp hr.tendsto_sum_nat _ hε')).exists
  have ha := (h.absolute n).const_mul (2 * (4*‖z‖)^n / (n.factorial:ℝ))
  have he : 2 * (4*‖z‖)^n / (n.factorial:ℝ) * ((n.factorial:ℝ) * d n) < ε/3 := by
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    rw [mul_pow] at hn
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hd n)) (by positivity)) (by norm_num)).trans_lt hn
  filter_upwards [h.integrable,ha.eventually (gt_mem_nhds he),
    Metric.tendsto_nhds.mp (h.trunc z n) _ hε'] with u hu hv hw
  have hh := (laplace_error hu hz n).trans_lt hv
  rw [← dist_eq_norm] at hh
  have h₁ := dist_triangle (laplace (P u) z) (laplacePoly (P u) z n) r
  have h₂ := dist_triangle (laplacePoly (P u) z n) (∑ q ∈ range n, z^q * d q) r
  linarith

theorem MomentArray.compact (h : MomentArray l P d) :
    ∃ S : Set (ProbabilityMeasure ℝ), IsCompact S ∧ ∀ᶠ u in l, P u ∈ S := by
  refine compact_laws (g := fun x ↦ |x|) (M := ↑(Nat.factorial 1) * d 1 + 1)
    abs_nonneg (fun a _ ↦ ?_) ?_
  · simpa only [Metric.closedBall,Real.dist_eq,sub_zero] using isCompact_closedBall (0:ℝ) a
  · filter_upwards [h.integrable,(h.absolute 1).eventually
      (gt_mem_nhds (lt_add_one _))] with u hu hv
    exact ⟨by simpa using hu.abs 1,by simpa [absPower] using hv.le⟩

/-- All weak cluster laws have the same transform on an interval, hence
on the entire negative half-line. No exponential moment of the approximants
at any positive argument is required. -/
theorem MomentArray.continue_laplace (h : MomentArray l P d)
    {G : ℝ → ℝ} (hg : AnalyticOnNhd ℝ G (Set.Iio 0))
    (hs : ∀ᶠ t in 𝓝[<] (0:ℝ), Tendsto (fun u ↦ laplace (P u) t) l (𝓝 (G t)))
    (hz : z < 0) : Tendsto (fun u ↦ laplace (P u) z) l (𝓝 (G z)) := by
  obtain ⟨S,hS,he⟩ := h.compact
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun r hr ↦ ?_
  obtain ⟨Q,hQ⟩ := compact_limit hS he hr
  have hh : ∀ᶠ t in 𝓝[<] (0:ℝ), laplace Q t = G t := by
    filter_upwards [hs,self_mem_nhdsWithin] with t ht ht'
    exact tendsto_nhds_unique (laplace_tendsto hQ (show t < 0 from ht').le)
      (ht.mono_left hr)
  have hi := (eventually_nhdsWithin_iff.mp hh).eventually_nhds
  obtain ⟨y,ha,hb⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Set.Iio 0 from
    self_mem_nhdsWithin).and (hi.filter_mono nhdsWithin_le_nhds)).exists
  have hc : laplace Q =ᶠ[𝓝 y] G := by
    filter_upwards [hb,isOpen_Iio.mem_nhds ha] with t ht ht'
    exact ht ht'
  rw [← (laplace_analytic Q).eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Iio ha hc (show z ∈ Set.Iio 0 from hz)]
  exact laplace_tendsto hQ hz.le

end Occupation

end
end
end PolynomialVisits
