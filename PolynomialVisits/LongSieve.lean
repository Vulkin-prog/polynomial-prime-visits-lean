module

public import PolynomialVisits.RelativeTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative sieve with a long auxiliary period -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative
open scoped Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {S T W : Finset ℕ}
  {C L u₀ σ : ℝ} {d N K : ℕ} {f : ℕ → ℝ} {v : ℕ → ι → ℕ}

/-- Only the length left after accounting for the coprime period is needed. -/
theorem Scale.long_period (h : Scale P C σ L K) (hp : ∀ p ∈ T, p.Prime)
    (hv : (cost T v:ℝ) ≤ exp (σ*L/50)) (s : ι → ℤ)
    (hs : exp (9*σ*L/10) * d ≤ ((sample P s N).card:ℝ)) :
    (((range N \ sample P s N).card:ℝ) + 1) * (d * modulus (forced T v K) v:ℕ) ≤
      exp (-(1005*(σ/2000)*L)) * (sample P s N).card := by
  have hL : 0 < L := by linarith [h.length]
  have hσ := h.positive
  have he := h.test_period hp (d := 1) (by rw [Nat.cast_one,one_le_exp_iff];positivity) hv
  rw [one_mul] at he
  have hd := le_trans (add_le_add_left (Nat.cast_le.mpr (deleted_le h.family s N)) 1) h.zeros
  rw [Nat.cast_mul,mul_comm (d:ℝ),←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hd he (by positivity) (exp_pos _).le)
    (Nat.cast_nonneg _)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs (exp_pos _).le))
  rw [←mul_assoc,←exp_add,←exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [mul_pos hσ hL]))
    (Nat.cast_nonneg _)

theorem Scale.long_sieve (h : Scale P C σ L K)
    (hu : sieveThreshold C (σ/2000) ≤ u₀)
    (hl : u₀ ≤ L / log L)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (hv : (cost T v:ℝ) ≤ exp (σ*L/50))
    (hf : Period d f) (hc : ∀ p ∈ T, Nat.Coprime d p) (s : ι → ℤ)
    (hs : exp (9*σ*L/10) * d ≤ ((sample P s N).card:ℝ)) :
    |average (sample P s N) (fun z ↦ f z * prescribe P s T v z) -
      density d f * model P s T v| ≤
      11 * loss (σ/2000) u₀ * (density d f * model P s T v) := by
  have hσ := h.positive
  have hL : 0 < L := by linarith [h.length]
  have hr := regime_of_range h.roots.pos (by positivity : 0 < σ/2000) h.length
    h.log_length hu hl
  have hz : 0 < (sample P s N).card :=
    Nat.cast_pos (α := ℝ) |>.mp ((mul_pos (exp_pos _) (Nat.cast_pos.mpr hf.pos)).trans_le hs)
  have he := h.long_period hp hv s hs
  have ht := h.roots.system h.threshold hp hc v s
  obtain ⟨h₁,h₂⟩ := prescribed_crt (T := forced T v K)
    (fun p hh ↦ hp p (mem_filter.mp hh).1) hf
    (fun p hh ↦ hc p (mem_filter.mp hh).1) P s v
  have hi := hr.interval h₁ ht
    (fun p hh ↦ h.roots.first s (hp p (skipped_props hh).1))
    (fun p hh ↦ hb p (skipped_props hh).1) (sample_sub P s N) hz he
  simpa only [h₂,mul_assoc,split_prescription,split_model P s hp] using hi

theorem Scale.long_mass (h : Scale P C σ L K)
    (hu : sieveThreshold C (σ/2000) ≤ u₀)
    (hl : u₀ ≤ L / log L)
    (hf : Period d f) (s : ι → ℤ)
    (hs : exp (9*σ*L/10) * d ≤ ((sample P s N).card:ℝ)) :
    |average (sample P s N) f - density d f| ≤
      11 * loss (σ/2000) u₀ * density d f := by
  have hc : (cost (∅ : Finset ℕ) (0 : ℕ → ι → ℕ):ℝ) ≤ exp (σ*L/50) := by
    have := h.positive
    have hL : 0 < L := by linarith [h.length]
    simp only [cost,prod_empty,Nat.cast_one,one_le_exp_iff]
    positivity
  have hh := h.long_sieve hu hl (by simp) (by simp) hc hf (by simp) s hs
  simpa only [model,prescribe,prod_empty,mul_one] using hh

def weighted (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ) (T : Finset ℕ)
    (f : ℕ → ℝ) (a : T → ι → ℕ) :=
  average (sample P s N) (fun z ↦ f z * flag (listing P s T z = a))

theorem Scale.long_weight (h : Scale P C σ L K)
    (hu : sieveThreshold C (σ/2000) ≤ u₀)
    (hl : u₀ ≤ L / log L)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (hf : Period d f) (hc : ∀ p ∈ T, Nat.Coprime d p) (s : ι → ℤ)
    (hs : exp (9*σ*L/10) * d ≤ ((sample P s N).card:ℝ))
    (a : T → ι → ℕ) (ha : (bill a:ℝ) ≤ exp (σ*L/100)) :
    |weighted P s N T f a - density d f * distribution P s T a| ≤
      11 * loss (σ/2000) u₀ * (density d f * distribution P s T a) := by
  have he : (cost T (extend a):ℝ) ≤ exp (σ*L/50) := by
    rw [cost_extend]
    exact ha.trans (exp_le_exp.mpr (by linarith [mul_pos h.positive (h.regime hu hl).length]))
  rw [←model_extend]
  have hw : weighted P s N T f a =
      average (sample P s N) (fun z ↦ f z * prescribe P s T (extend a) z) := by
    unfold weighted average
    congr 1
    refine sum_congr rfl fun z hz ↦ ?_
    dsimp only
    rw [prescribe_iff hp (mem_filter.mp hz).2]
    apply congrArg (f z * ·)
    apply congrArg flag
    unfold listing
    rw [funext_iff]
    exact propext ⟨fun h p hp ↦ by simpa [extend,hp] using h ⟨p,hp⟩,
      fun h p ↦ by simpa [extend,p.2] using h p p.2⟩
  rw [hw]
  exact h.long_sieve hu hl hp hb he hf hc s hs

end Valuations

end
end
end PolynomialVisits
