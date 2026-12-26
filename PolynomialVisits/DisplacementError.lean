module

public import PolynomialVisits.SingleShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common displacement, even simultaneously for every choice of counting convention -/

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
variable {R : Matched P s E W} {G : WithCounts R}
variable {m : ι → Bool} {z : Space ι W}

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
  {R₀ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₀ : WithCounts R₀)
  (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
  (hb : 1 ≤ B) (hm : 32 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M)

def missed (P : ι → ℤ[X]) (s : ι → ℤ) (L M t : ℝ) (z : Space ι W) :=
  ∃ m : ι → Bool, actual P s L t m z ≠ asInt (poissonAt L t z) + shift P s L M m z

def normalLoss (c t : ℝ) := exp (-(c*t^2*log (2+t)))

theorem normalLoss_pos (c t : ℝ) : 0 < normalLoss c t := exp_pos _

theorem normalLoss_anti (hc : 0 ≤ c) (ht : 0 ≤ t) (h : t ≤ x) :
    normalLoss c x ≤ normalLoss c t :=
  exp_le_exp.mpr (neg_le_neg (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h 2) hc)
    (log_le_log (by linarith) (by linarith))
    (log_nonneg (by linarith)) (by positivity)))

theorem tailRate_le (ι : Type*) [Fintype ι] (hs : 0 < σ) (hb : 1 ≤ B) :
    tailRate ι σ B ≤ σ/2000 := by
  have hp := one_le_price ι hb
  have hh : 0 < 2*price ι B := by linarith
  exact ((div_le_iff₀ hh).mpr ((min_le_left _ _).trans
    (le_mul_of_one_le_right (by positivity) (by linarith))))

theorem split_support {α : Type*} {μ : α → ℝ} (h : Weight μ) {A H K : α → Prop}
    (hu : ∀ a, μ a ≠ 0 → A a → H a ∨ K a) :
    prob μ A ≤ prob μ H + prob μ K := by
  refine le_trans ?_ (h.union_le (E := fun a ↦ μ a ≠ 0 ∧ A a)
    (fun a ha ↦ hu a ha.1 ha.2))
  refine hasSum_le (fun a ↦ ?_) (h.event _) (h.event _)
  by_cases ha : μ a = 0 <;> simp [Matching.part,ha]

def startTime (C σ : ℝ) := max 32 (sieveThreshold C (σ/2000))

def mismatchCost (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  45 + tailFactor ι C σ B + (normalLoss (tailRate ι σ B) (startTime C σ))⁻¹

theorem mismatchCost_ge (ι : Type*) [Fintype ι] (C σ B : ℝ) :
    45 + tailFactor ι C σ B ≤ mismatchCost ι C σ B :=
  le_add_of_nonneg_right (inv_nonneg.mpr (normalLoss_pos ..).le)

theorem mismatchCost_pos (ι : Type*) [Fintype ι] (C σ B : ℝ) :
    0 < mismatchCost ι C σ B :=
  lt_of_lt_of_le (by linarith [tailFactor_ge ι C σ B]) (mismatchCost_ge ..)

include H hv hb hm hz in
theorem Prescription.displacement (ht : 1 ≤ t) (ht' : t ≤ M) :
    prob G₀.law (missed P s L M t) ≤
      mismatchCost ι C σ B * normalLoss (tailRate ι σ B) t +
      prob G₀.law (WithCounts.issue (observed L t B)) := by
  have hc := tailRate_pos ι H.scale.positive hb
  have h₀ := zero_lt_one.trans_le ht
  by_cases hu : startTime C σ ≤ t
  · have hh : t ≤ t^2 := by nlinarith
    obtain ⟨hl,hh'⟩ := max_le_iff.mp hu
    have ha := H.sameshift (D := ι → ℤ) R₀ hb hl ht' (hh'.trans hh) hz
    have hd := H.dtail R₀ hv hb hm hz (sq_nonneg t) (pow_le_pow_left₀ h₀.le ht' 2)
    have h₁ : exp (-(σ/2000*t^2*log (2+t))) ≤ normalLoss (tailRate ι σ B) t :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (tailRate_le ι H.scale.positive hb) (sq_nonneg _))
        (log_nonneg (by linarith))))
    have h₂ : loss (tailRate ι σ B) (t^2) ≤ normalLoss (tailRate ι σ B) t :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (log_le_log (by linarith) (by linarith)) (by positivity)))
    rw [←G₀.first_event] at ha hd
    have h₃ : 0 ≤ tailFactor ι C σ B := (by norm_num : (0:ℝ) ≤ 46).trans (tailFactor_ge ..)
    have he := add_le_add (ha.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
      (hd.trans (mul_le_mul_of_nonneg_left h₂ h₃))
    rw [←add_mul] at he
    have hf := he.trans (mul_le_mul_of_nonneg_right (mismatchCost_ge ..) (normalLoss_pos ..).le)
    refine le_trans ?_ (add_le_add_left hf _)
    rw [add_assoc]
    refine le_trans ?_ (add_le_add_right (G₀.weight.union_le (E :=
      fun z ↦ t^2 ≤ discrepancy P s z.1 ∨ WithCounts.issue (observed L t B) z) (fun _ x ↦ x)) _)
    apply split_support G₀.weight
    rintro z hpos ⟨m,hhm⟩
    by_cases h : t^2 ≤ discrepancy P s z.1
    · exact .inr (.inl h)
    by_cases h' : WithCounts.issue (observed L t B) z
    · exact .inr (.inr h')
    refine .inl ⟨t,⟨le_rfl,ht'⟩,score m,fun heq ↦ hhm ?_⟩
    rw [shift,ite_eq_left ((le_of_not_ge h).trans (pow_le_pow_left₀ h₀.le ht' 2)),←heq,
      ←simulated_eq G₀ z hpos m h' (fun p hp ↦
        ⟨(mem_observed.mp hp).1,(mem_observed.mp hp).2.2⟩)]
    exact (add_sub_cancel _ _).symm
  · have hu' := normalLoss_anti hc.le h₀.le (le_of_not_ge hu)
    have hw := (G₀.weight.bound (missed P s L M t)).trans_eq G₀.law_sum.tsum_eq
    refine hw.trans (le_add_of_le_of_nonneg ?_ (G₀.weight.prob_nonneg _))
    rw [←inv_mul_cancel₀ (normalLoss_pos (tailRate ι σ B) (startTime C σ)).ne']
    exact mul_le_mul (le_add_of_nonneg_left (by linarith [tailFactor_ge ι C σ B]))
      hu' (normalLoss_pos ..).le (mismatchCost_pos ..).le

end
end
end PolynomialVisits.Valuations
