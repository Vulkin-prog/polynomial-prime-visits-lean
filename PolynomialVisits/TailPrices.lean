module

public import PolynomialVisits.BillPeak
public import PolynomialVisits.ListDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exponential cost of changing mass only above a sieve cutoff -/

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

variable (h₀ : onset ι C A B F ≤ t)
  (hφ : Lifts φ l)
  {a₀ : κ → ℤ}
variable {w₀ : T → ℝ} (hp : ∀ p ∈ T, p.Prime)
  (hw : ∀ p, 1 ≤ w₀ p) (hratio : ∀ p : T, w₀ p / p.val ≤ 3/4)
variable (ht' : t ≤ M) (hg : (64*C*(8*B+12))^2 ≤ u₀)

def upperTilt (L M B u₀ : ℝ) (p : observed L M B) :=
  if p.val ∈ above L M B u₀ then exp (log (2+u₀)/4) else 1

include h in
theorem upper_tilt_bounds (p : observed L M B) :
    1 ≤ upperTilt L M B u₀ p ∧ upperTilt L M B u₀ p / p.val ≤ 3/4 := by
  rw [upperTilt]
  split
  next hh =>
    refine ⟨one_le_exp_iff.mpr (by linarith [h.weight]),?_⟩
    refine small_ratio (mem_above hh).1 (le_trans ?_ ((lt_log_iff_exp_lt
      (Nat.cast_pos.mpr (mem_above hh).1.pos)).mpr (mem_above hh).2.1).le)
    rw [le_div_iff₀ h.pos]
    linarith [h.range]
  next =>
    have hh : (2:ℝ) ≤ p.val := by exact_mod_cast (mem_observed.mp p.2).1.two_le
    exact ⟨le_rfl, (div_le_iff₀ (by linarith : 0 < (p.val:ℝ))).mpr (by linarith)⟩

include h hg in
theorem upper_tilt_cost (hb : 1 ≤ B) :
    (∏ p, powerCost C (upperTilt L M B u₀) p) ≤
      loss (1/8) u₀ * exp (log (2+u₀)/4*u₀) := by
  simp only [powerCost,←exp_sum,loss,←exp_add,exp_le_exp]
  let V (p : ℕ) := 4*C*(exp (log (2+u₀)/4)-1)*(p:ℝ)⁻¹
  have he : (∑ p : observed L M B, 4*C*(upperTilt L M B u₀ p - 1)/p.val) =
      ∑ p ∈ above L M B u₀, V p := by
    refine Eq.trans ?_ ((sum_attach (observed L M B)
      (fun p ↦ if p ∈ above L M B u₀ then V p else 0)).trans ?_)
    · apply sum_congr rfl
      intro p _
      by_cases hp' : p.val ∈ above L M B u₀ <;>
        simp [upperTilt,V,hp',div_eq_mul_inv]
    · refine (sum_subset (show above L M B u₀ ⊆ observed L M B from sdiff_subset)
        (f := fun p ↦ if p ∈ above L M B u₀ then V p else 0)
        (fun _ _ hp ↦ ite_eq_right hp)).symm.trans ?_
      exact sum_congr rfl fun p hp ↦ ite_eq_left hp
  rw [he]
  unfold V
  rw [←mul_sum]
  linarith [upper_price (M := M) h hb hg]

def upperList (u₀ : ℝ) (a : observed L M B → ι → ℕ) :=
  project (show above L M B u₀ ⊆ observed L M B from sdiff_subset) a

omit [DecidableEq ι] in
theorem upper_identity (u₀ : ℝ) (a : observed L M B → ι → ℕ) :
    distribution P s (observed L M B) a *
      exp (log (2+u₀)/4 * height (upperList u₀ a)) =
        arrayWeight (powerWeight P s (upperTilt L M B u₀)) a := by
  let V (p : observed L M B) :=
    if p.val ∈ above L M B u₀ then log (2+u₀)/4 * high (a p) else 0
  have he : log (2+u₀)/4 * height (upperList u₀ a) = ∑ p, V p := by
    rw [split_sum (show above L M B u₀ ⊆ observed L M B from sdiff_subset) V]
    rw [sum_eq_zero (s := (univ : Finset ↥(observed L M B \ above L M B u₀)))
      (f := project sdiff_subset V) (fun p _ ↦ ite_eq_right (mem_sdiff.mp p.2).2),
      add_zero,height,mul_sum]
    exact sum_congr rfl fun p _ ↦ (ite_eq_left p.2).symm
  rw [he,exp_sum,distribution,←prod_mul_distrib,arrayWeight]
  refine prod_congr rfl fun p _ ↦ ?_
  by_cases hp' : p.val ∈ above L M B u₀
  · simp only [V,powerWeight,upperTilt,hp',ite_true]
    rw [mul_comm (log _ / 4),exp_natCast_mul]
  simp [V,powerWeight,upperTilt,hp']

include H h hf hd ha hr hl hz hu h₀ hφ ht' hg in
theorem atomc (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (distribution P s (observed L M B))
        (fun a ↦ level φ L t m a = k ∧ u₀ < height (upperList u₀ a)) ≤
      loss (1/8) u₀ * localBound l C := by
  have hp' : ∀ p ∈ observed L M B, p.Prime := fun _ h' ↦ (mem_observed.mp h').1
  have hs := (band_time (u₀ := u₀) h.length ht').trans
    (band_subset h.length.le hf.base (by linarith [h.size]))
  refine power_peak H h hf hd ha hr hl hz hu h₀ hs hφ hp'
    (w₀ := upperTilt L M B u₀) (fun p ↦ (upper_tilt_bounds h p).1)
    (fun p ↦ (upper_tilt_bounds h p).2)
    m k _ (exp_pos _) ?_ (upper_tilt_cost h hg hf.base)
  intro a h'
  rw [←upper_identity]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h'.le
    (by linarith [h.weight]))) (distribution_nonneg hp' P s a)

end
end
end PolynomialVisits.Valuations
