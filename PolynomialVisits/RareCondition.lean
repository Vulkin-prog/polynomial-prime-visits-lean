module

public import PolynomialVisits.RelativeTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Empirical probabilities after prescribing a rare cell -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}

def conditioned {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ) (S : Finset ℕ)
    (v : ℕ → ι → ℕ) := (sample P s N).filter (fun z ↦ ∀ p ∈ S, order P s z p = v p)

omit [Fintype ι] in
theorem condition_card (hp : ∀ p ∈ S, p.Prime) (P : ι → ℤ[X]) (s : ι → ℤ)
    (N : ℕ) (v : ℕ → ι → ℕ) :
    average (sample P s N) (prescribe P s S v) =
      (conditioned P s N S v).card / ((sample P s N).card : ℝ) := by
  unfold average conditioned
  congr 1
  rw [←sum_boole]
  exact sum_congr rfl fun z hz ↦ by
    rw [prescribe_iff hp (mem_filter.mp hz).2,flag]
    split_ifs <;> rfl

omit [Fintype ι] in
theorem restrict_average {α : Type*} (S : Finset α) (H : α → Prop) [DecidablePred H] (f : α → ℝ)
    (hp : 0 < (S.filter H).card) :
    average (S.filter H) f * ((S.filter H).card / (S.card:ℝ)) =
      average S (fun z ↦ f z * flag (H z)) := by
  have hc : ((S.filter H).card:ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  rw [average,←mul_div_assoc,div_mul_cancel₀ _ hc]
  simp [average,sum_filter,flag]

omit [Fintype ι] in
theorem conditioned_mul (hf : 0 < (conditioned P s N S v).card) (f : ℕ → ℝ) :
    average (conditioned P s N S v) f *
        ((conditioned P s N S v).card / ((sample P s N).card : ℝ)) =
      average (sample P s N) (fun z ↦ f z * flag (∀ p ∈ S, order P s z p = v p)) :=
  restrict_average (sample P s N) (fun z ↦ ∀ p ∈ S, order P s z p = v p) f hf

theorem loss_tiny (h : Regime C c L u₀) : 11 * loss c u₀ ≤ 1/2 := by
  have hh : 10 ≤ c*u₀*log (2+u₀) :=
    h.room.trans (le_mul_of_one_le_right (mul_pos h.rate h.pos).le h.weight)
  have he : 6 ≤ exp (c*u₀*log (2+u₀)/2) :=
    le_trans (by linarith) (add_one_le_exp _)
  have ha : 36 ≤ exp (c*u₀*log (2+u₀)) := by
    have hu := mul_self_le_mul_self (by norm_num) he
    rw [←exp_add,add_halves] at hu
    norm_num at hu
    exact hu
  rw [loss,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith

theorem normalize_ratio {a b d₁ m δ : ℝ} (hb : 0 < b) (hm : 0 ≤ m)
    (hδ : δ ≤ 1/2) (ha : |a - b| ≤ δ * b)
    (hr : |d₁ * a - m * b| ≤ δ * (m * b)) :
    |d₁ - m| ≤ 4 * δ * m := by
  have h₀ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ha) hb
  have hb' : b ≤ 2*a := by nlinarith [(abs_le.mp ha).1]
  have h₁ : 0 < a := by linarith
  apply le_of_mul_le_mul_right _ h₁
  rw [←abs_of_pos h₁,←abs_mul,abs_of_pos h₁,
    show (d₁ - m)*a = (d₁*a - m*b) - m*(a-b) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hm]
  calc
    _ ≤ δ * (m*b) + m * (δ*b) := add_le_add hr (mul_le_mul_of_nonneg_left ha hm)
    _ = 2 * δ * m * b := by ring
    _ ≤ 2 * δ * m * (2*a) := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

end
end
end PolynomialVisits.Valuations
