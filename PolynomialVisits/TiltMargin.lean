module

public import PolynomialVisits.BiasedLists
public import PolynomialVisits.TailPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slack in the domain of the generating function, including both extra powers -/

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

structure Inside (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ) (R δ : ℝ) : Prop where
  size : tiltRadius θ ≤ R
  slack : 0 < δ
  width : δ ≤ 1/4
  bound : ∀ p : ℕ, p.Prime → cutAt (exp L) t < (p:ℝ) →
    lambdaPlus m θ ≤ (1-2*δ) * log p

def ratioCap (δ : ℝ) := exp (-(δ * log 2))

theorem ratioCap_lt (hδ : 0 < δ) : ratioCap δ < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hδ (log_pos (by norm_num))))

theorem Inside.log_bound (h : Inside L t m θ R δ) (hp : p.Prime) :
    logRatio L t m θ p ≤ (1-2*δ) * log p := by
  unfold logRatio
  split
  · exact h.bound p hp ‹_›
  · exact mul_nonneg (by linarith [h.width]) (log_nonneg (by exact_mod_cast hp.pos))

theorem Inside.ratio (h : Inside L t m θ R δ) (hp : p.Prime) (ha : a ≤ δ * log p) :
    exp (logRatio L t m θ p) * exp a / p ≤ ratioCap δ := by
  have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have he : log 2 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  rw [←exp_add,←exp_log hp₀,←exp_sub,ratioCap,exp_le_exp]
  linarith [h.log_bound hp,mul_le_mul_of_nonneg_left he h.slack.le]

theorem Inside.admitted (h : Inside L t m θ R δ) (hp : ∀ p ∈ T, p.Prime) :
    Admitted L t m θ T R (ratioCap δ) := by
  refine ⟨h.size,hp,ratioCap_lt h.slack,fun p ht ↦ ?_⟩
  have hz : 0 ≤ δ * log p :=
    mul_nonneg h.slack.le (log_nonneg (by exact_mod_cast (hp p ht).pos))
  simpa only [exp_zero,mul_one] using h.ratio (hp p ht) hz

theorem Inside.rankin_ratio (h : Inside L t m θ R δ) (hp : p.Prime)
    (hu : 2 * rankin u₀ L ≤ δ) :
    exp (logRatio L t m θ p) * exp (rankin u₀ L * log p) / p ≤ ratioCap δ :=
  h.ratio hp (mul_le_mul_of_nonneg_right (by linarith [h.slack])
    (log_nonneg (by exact_mod_cast hp.pos)))

theorem Inside.upper (h : Inside L t m θ R δ) (H : Regime A c L u₀)
    (hu : 2 * rankin u₀ L ≤ δ) (p : observed L M B) :
    exp (logRatio L t m θ p) * upperTilt L M B u₀ p / p.val ≤ ratioCap δ := by
  have hp := (mem_observed.mp p.2).1
  rw [upperTilt]
  split
  next hh =>
    apply h.ratio hp
    have hz := H.pos
    have hl := H.length
    have hm : L/u₀ < log p.val := (lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).mpr
      (mem_above hh).2.1
    calc
      _ = 2 * rankin u₀ L * (L/u₀) := by unfold Valuations.rankin; field_simp; ring
      _ ≤ δ * (L/u₀) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hm.le h.slack.le
  rw [mul_one]
  exact (h.admitted (T := observed L M B)
    (fun p hh ↦ (mem_observed.mp hh).1)).bound _ p.2

theorem inside_uniform (hp₀ : p₀.Prime) (ha : a < log p₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ (L t R : ℝ) (m : ι → Bool) (θ : ι → ℝ),
      (∀ p : ℕ, p.Prime → cutAt (exp L) t < (p:ℝ) → p₀ ≤ p) →
      tiltRadius θ ≤ R → lambdaPlus m θ ≤ a → Inside L t m θ R δ := by
  have hh : 1 < (p₀:ℝ) := by exact_mod_cast hp₀.one_lt
  have hl := log_pos hh
  let δ := min (1/4) ((log p₀ - a) / (2 * log p₀))
  have hd : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hb : δ ≤ 1/4 := min_le_left ..
  refine ⟨δ,hd,hb,fun L t R m θ hp hr hg ↦ ⟨hr,hd,hb,fun p h₁ h₂ ↦ ?_⟩⟩
  have hx := (le_div_iff₀ (by positivity : 0 < 2 * log p₀)).mp
    (show δ ≤ (log p₀ - a) / (2 * log p₀) from min_le_right ..)
  exact (show lambdaPlus m θ ≤ (1-2*δ) * log p₀ from by linarith).trans
    (mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr hp₀.pos) (Nat.cast_le.mpr (hp p h₁ h₂))) (by linarith))

theorem compact_inside {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hp₀ : p₀.Prime) {f : X → ι → ℝ}
    (hf : ∀ i, ContinuousOn (fun x ↦ f x i) K)
    (hlam : ∀ x ∈ K, lambdaPlus m (f x) < log p₀) :
    ∃ R δ : ℝ, 0 ≤ R ∧ 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ (L t : ℝ), (∀ p : ℕ, p.Prime → cutAt (exp L) t < (p:ℝ) → p₀ ≤ p) →
      ∀ x ∈ K, Inside L t m (f x) R δ := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨0,1/4,le_rfl,by norm_num,le_rfl,by simp [h]⟩
  have hc : ContinuousOn (fun x ↦ tiltRadius (f x)) K :=
    continuousOn_finsetSum _ (fun i _ ↦ (hf i).abs)
  have he : ContinuousOn (fun x ↦ lambdaPlus m (f x)) K := by
    refine continuousOn_finsetSum _ (fun i _ ↦ ?_)
    by_cases hm : m i
    · simpa only [hm,ite_true] using (hf i).sup (continuousOn_const (c := (0:ℝ)))
    · simp [hm,continuousOn_const]
  obtain ⟨x,hx,hb⟩ := hK.exists_isMaxOn h hc
  obtain ⟨y,hy,hu⟩ := hK.exists_isMaxOn h he
  obtain ⟨δ,hd,hw,hg⟩ := inside_uniform (ι := ι) hp₀ (hlam y hy)
  exact ⟨_,δ,radius_pos (f x),hd,hw,fun L t hp z hz ↦
    hg L t _ m (f z) hp (hb hz) (hu hz)⟩

theorem compact_projection {κ : Type*} [Fintype κ] [DecidableEq ι]
    (φ : (ι → ℤ) →+ (κ → ℤ)) {K : Set (κ → ℝ)}
    (hK : IsCompact K) (hp₀ : p₀.Prime)
    (hlam : ∀ v ∈ K, lambdaPlus m (angle φ v) < log p₀) :
    ∃ R δ : ℝ, 0 ≤ R ∧ 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ (L t : ℝ), (∀ p : ℕ, p.Prime → cutAt (exp L) t < (p:ℝ) → p₀ ≤ p) →
      ∀ v ∈ K, Inside L t m (angle φ v) R δ := by
  refine compact_inside hK hp₀ ?_ hlam
  intro i
  exact continuousOn_finsetSum _ fun j _ ↦
    continuousOn_const.mul (continuous_apply j).continuousOn

end Valuations

end
end
end PolynomialVisits
