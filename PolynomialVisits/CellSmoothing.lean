module

public import PolynomialVisits.PrimeSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local smoothing for projected sums over sets of primes -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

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
variable {i j : ι}
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {R : Matched P s E W} {m : ι → Bool} {Y : ℕ → ℝ}

variable {A H₀ D₀ F J G : ℝ}
  (H : RootLimit P C) (h : Regime C c L u₀)
  (hf : RateError P B F) (hd : Carrier P s d)
  (ha : 0 ≤ A) (hr : log d ≤ A*L) (hl : 1 ≤ log L)
  (ht : 32 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t) (hu : u₀ ≤ 2*t^2)
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {U : T → (ι → ℕ) → ℝ} {D : T → ℝ} {η₀ : ℝ}

variable (h₀ : onset ι C A B F ≤ t) (hT : band L t u₀ ⊆ T)
  (hU : Comparison P s T U D η₀) (hφ : Lifts φ l)
  {a₀ : κ → ℤ}

theorem band_time (hL : 0 < L) (ht' : t ≤ M) :
    band L t u₀ ⊆ band L M u₀ := by
  intro p hp
  obtain ⟨hp,hq,hw⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨hp,lt_of_le_of_lt (cutAt_anti (one_lt_exp_iff.mpr hL) ht') hq,hw⟩

include H h hf hd ha hr hl hz hu h₀ hT hU in
omit [DecidableEq ι] in
theorem Comparison.gains (i : ι) :
    1/(4*η₀)*t ≤ ∑ p : T, gain P s L t η₀ p i := by
  have he := hU.size
  rw [←show T.attach = (univ : Finset T) from Finset.attach_eq_univ]
  refine le_trans ?_ (sum_attach T (fun p ↦ gain P s L t η₀ p i)).symm.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hT fun p hp _ ↦ ?_)
  · calc
      _ = t/2 / (2*η₀) := by field_simp; ring
      _ ≤ (∑ p ∈ band L t u₀, commonPart P s p i) / (2*η₀) :=
        div_le_div_of_nonneg_right (available_half H h hf hd ha hr hl hz hu h₀ i)
          (by positivity)
      _ = _ := by
        rw [sum_div]
        exact sum_congr rfl fun p hp ↦ by rw [gain,ite_eq_left (mem_band.mp hp).2.1]
  · rw [gain];split
    · exact div_nonneg (commonPart_nonneg (hU.prime _ hp) ..) (by positivity)
    · exact le_rfl

include H h hf hd ha hr hl hz hu h₀ hT hU hφ in
theorem Comparison.peak (m : ι → Bool) (V : Finset (T → ι → ℕ)) (k : κ → ℤ) :
    √t ^ Fintype.card κ * finiteAtom V (arrayWeight U) (level φ L t m) k ≤
      (∏ p, D p) * smoothing κ (slopeDecay l (1/(4*η₀))) := by
  have he := hU.size
  have ht' : 0 < t := by linarith [(max_le_iff.mp h₀).1]
  rw [level_eq]
  exact (hU.spread φ L t m).peak hφ (by positivity) ht'
    (Comparison.gains H h hf hd ha hr hl hz hu h₀ hT hU) V k

include H h hf hd ha hr hl hz hu h₀ hT hU hφ in
theorem Comparison.probability (m : ι → Bool) (k : κ → ℤ)
    (Q : (T → ι → ℕ) → Prop) {b R₀ : ℝ} (hb : 0 < b)
    (hw : ∀ a, Q a → distribution P s T a * b ≤ arrayWeight U a)
    (he : (∏ p, D p) ≤ R₀ * b) :
    √t ^ Fintype.card κ * prob (distribution P s T)
        (fun a ↦ level φ L t m a = k ∧ Q a) ≤
      R₀ * smoothing κ (slopeDecay l (1/(4*η₀))) := by
  let G := fun a ↦ level φ L t m a = k ∧ Q a
  have hh := ((H.weight hU.prime s).event G).mul_right b
  let g := √t ^ Fintype.card κ
  have hg : 0 ≤ g := by unfold g; positivity
  apply le_of_mul_le_mul_right _ hb
  rw [mul_assoc,←(hh.mul_left g).tsum_eq]
  apply (hh.mul_left g).summable.tsum_le_of_sum_le
  intro V
  rw [←mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hg)
    ((Comparison.peak H h hf hd ha hr hl hz hu h₀ hT hU hφ m V k).trans ?_)
  · unfold finiteAtom
    apply sum_le_sum
    intro a _
    have hn : 0 ≤ arrayWeight U a := prod_nonneg fun p _ ↦ hU.pos p _
    change Matching.part _ G a * b ≤ _
    by_cases h' : G a
    · rw [Matching.part,ite_eq_left h',ite_eq_left h'.1]
      exact hw a h'.2
    rw [Matching.part,ite_eq_right h',zero_mul]
    split <;> first | exact hn | exact le_rfl
  · rw [mul_right_comm R₀]
    exact mul_le_mul_of_nonneg_right he (smoothing_nonneg ..)

end
end
end PolynomialVisits.Valuations
