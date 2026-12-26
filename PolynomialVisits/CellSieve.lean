module

public import PolynomialVisits.AdmissibleSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative approximation for exact cells with an extra periodic test -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}

variable (h : Scale P C σ L K)
include h

theorem Scale.test_period (hp : ∀ p ∈ T, p.Prime)
    (hd : (d:ℝ) ≤ exp (σ*L/4)) (hv : (cost T v:ℝ) ≤ exp (σ*L/50)) :
    ↑(d * modulus (forced T v K) v) ≤ exp (σ*L/3) := by
  have hb := Nat.cast_le (α := ℝ) |>.mpr (forced_modulus hp v K)
  rw [Nat.cast_mul,Nat.cast_pow] at hb
  rw [Nat.cast_mul]
  have h₁ := mul_le_mul h.small (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 2)
    (sq_nonneg _) (exp_pos _).le
  refine le_trans (mul_le_mul hd (hb.trans h₁) (Nat.cast_nonneg _) (exp_pos _).le) ?_
  rw [sq,←exp_add,←exp_add,←exp_add,exp_le_exp]
  linarith [mul_pos h.positive (by linarith [h.length] : 0 < L)]

theorem Scale.cell_sieve (hn : exp (σ*L) ≤ (N:ℝ))
    (hu : sieveThreshold C (σ/2000) ≤ u₀)
    (hl : u₀ ≤ L / log L)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (hv : (cost T v:ℝ) ≤ exp (σ*L/50))
    (hf : Period d f) (hc : ∀ p ∈ T, Nat.Coprime d p) (hd : (d:ℝ) ≤ exp (σ*L/4))
    (s : ι → ℤ) :
    |average (sample P s N) (fun z ↦ f z * prescribe P s T v z) -
      density d f * model P s T v| ≤
      11 * loss (σ/2000) u₀ * (density d f * model P s T v) := by
  have hσ := h.positive
  have hL : 0 < L := by linarith [h.length]
  have hr := regime_of_range h.roots.pos (by positivity : 0 < σ/2000) h.length
    h.log_length hu hl
  have hs := h.sample_size hn s
  have hz : 0 < (sample P s N).card :=
    Nat.cast_pos (α := ℝ) |>.mp ((exp_pos _).trans_le hs)
  have he := size_condition (S := sample P s N) (N := N) hσ hL
    (le_trans (add_le_add_left (Nat.cast_le.mpr (deleted_le h.family s N)) 1) h.zeros)
    hs (h.test_period hp hd hv)
  have ht := h.roots.system h.threshold hp hc v s
  obtain ⟨h₁,h₂⟩ := prescribed_crt (T := forced T v K)
    (fun p hh ↦ hp p (mem_filter.mp hh).1) hf
    (fun p hh ↦ hc p (mem_filter.mp hh).1) P s v
  have hi := hr.interval h₁ ht
    (fun p hh ↦ h.roots.first s (hp p (skipped_props hh).1))
    (fun p hh ↦ hb p (skipped_props hh).1) (sample_sub P s N) hz he
  simpa only [h₂,mul_assoc,split_prescription,split_model P s hp] using hi

theorem Scale.cell (hn : exp (σ*L) ≤ (N:ℝ))
    (hu : sieveThreshold C (σ/2000) ≤ u₀) (hl : u₀ ≤ L / log L)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (hv : (cost T v:ℝ) ≤ exp (σ*L/50)) (s : ι → ℤ) :
    |average (sample P s N) (prescribe P s T v) - model P s T v| ≤
      11 * loss (σ/2000) u₀ * model P s T v := by
  have hd : (↑(1:ℕ):ℝ) ≤ exp (σ*L/4) := by
    rw [Nat.cast_one,one_le_exp_iff]
    have := h.positive
    have hl' : 0 < L := by linarith [h.length]
    positivity
  have he := h.cell_sieve hn hu hl hp hb hv Period.one (fun _ _ ↦ Nat.coprime_one_left _) hd s
  simp only [one_mul] at he
  simpa [density] using he

end
end
end PolynomialVisits.Valuations
