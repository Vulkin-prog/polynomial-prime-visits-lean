module

public import PolynomialVisits.DiscrepancyTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large deviations beyond the full deterministic multiplicity budget -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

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

def distanceCost (ι : Type*) [Fintype ι] (C B : ℝ) :=
  price ι B + 4*C*(8*B+12)

def distanceLimit (ι : Type*) [Fintype ι] (C B : ℝ) :=
  8*((Fintype.card ι:ℝ)+1) * distanceCost ι C B

theorem limit_ge (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (hb : 1 ≤ B) :
    price ι B ≤ distanceLimit ι C B ∧ 8*((Fintype.card ι:ℝ)+1) ≤ distanceLimit ι C B := by
  have hp := one_le_price ι hb
  have hx : price ι B ≤ distanceCost ι C B :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))
  have hr : 1 ≤ 8*((Fintype.card ι:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  exact ⟨hx.trans (le_mul_of_one_le_left (zero_le_one.trans (hp.trans hx)) hr),
    le_mul_of_one_le_right (zero_le_one.trans hr) (hp.trans hx)⟩

theorem RootLimit.full_height (H : RootLimit P C) (hl : 0 < L)
    (hb : 1 ≤ B) (hm : 0 ≤ M) (s : ι → ℤ) (x : ℝ) :
    prob (distribution P s (observed L M B)) (fun a ↦ x ≤ 1/4 * height a) ≤
      exp (4*C*(8*B+12) * exp M - x) := by
  have hp : ∀ p ∈ observed L M B, p.Prime := fun _ h ↦ (mem_observed.mp h).1
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have hh := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at hh
    exact hh
  have hx (p) (hh : p ∈ observed L M B) : exp (1/4) / p ≤ 3/4 := by
    apply small_ratio (hp p hh)
    exact le_trans (by linarith : 2*(1/4:ℝ) ≤ log 2)
      (log_le_log (by norm_num) (by exact_mod_cast (hp p hh).two_le))
  refine (H.weight hp s).exponential (w := fun a ↦ 1/4 * height a) ?_ (fun _ h ↦ h)
  intro V
  refine (H.sum_exp hp s (by norm_num) hx V).trans (exp_le_exp.mpr ?_)
  have ha : exp (1/4) ≤ 2 :=
    (le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp (by linarith)
  have he : 8*(B+M) + 4 ≤ (8*B+12) * exp M := by
    nlinarith [add_one_le_exp M]
  rw [mul_assoc (4*C) (8*B+12)]
  exact mul_le_mul (mul_le_of_le_one_right (mul_nonneg (by norm_num) H.pos) (by linarith))
    ((reciprocal_full hl hb hm).trans he) (by positivity) (by linarith [H.pos])

theorem Matched.on_support (R : Matched P s E W) {F G : ℕ × (W → ι → ℕ) → Prop}
    (h : ∀ z, z.1 ∈ E → F z → G z) : prob R.plan.law F ≤ prob R.plan.law G := by
  have he := R.union (H := G) (K := fun _ ↦ False)
    (fun z hz hf ↦ Or.inl (h z hz hf))
  rwa [prob_zero (H := fun _ ↦ False) (fun _ hh ↦ hh.elim),add_zero] at he

theorem Matched.high (R : Matched P s E (observed L M B)) (H : RootLimit P C)
    (hv : BoundedValues P s E L B) (hl : 0 < L) (hb : 1 ≤ B) (hm : 0 ≤ M)
    (ht : distanceLimit ι C B * exp M ≤ t) :
    prob R.plan.law (fun z ↦ t ≤ discrepancy P s z) ≤
      exp (-(t / (8*((Fintype.card ι:ℝ)+1)))) := by
  let a := 8*((Fintype.card ι:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  let x := t/a + 4*C*(8*B+12) * exp M
  refine (R.on_support ?_).trans ((R.second _).trans_le
    ((H.full_height hl hb hm s x).trans_eq ?_))
  · intro z hz h
    have he := (le_div_iff₀ ha).mpr (show distanceCost ι C B * exp M * a ≤ t by
      unfold a; rw [mul_comm _ (8*_),←mul_assoc]; exact ht)
    have h₁ := (distance_le_volume (listing P s (observed L M B) z.1) z.2).trans
      (add_le_add (hv.full_volume hl hz) (volume_le_height z.2))
    have h₂ : t - a/2 * (price ι B * exp M) ≤ a * (1/8 * height z.2) := by
      have hh := h.trans h₁
      have hB := zero_lt_one.trans_le hb
      unfold a price
      linarith [height_nonneg z.2,exp_pos M,
        show 0 ≤ (Fintype.card ι:ℝ)*exp M by positivity,
        show 0 ≤ (Fintype.card ι:ℝ)^2*B*exp M by positivity,
        show 0 ≤ (Fintype.card ι:ℝ)^2*exp M by positivity,
        show 0 ≤ (Fintype.card ι:ℝ)*B*exp M by positivity]
    have h₃ : t/a ≤ 1/8 * height z.2 + 1/2 * price ι B * exp M :=
      (div_le_iff₀ ha).mpr (by linarith)
    unfold x
    unfold distanceCost at he
    linarith
  congr 1
  unfold x a
  ring

end
end
end PolynomialVisits.Valuations
