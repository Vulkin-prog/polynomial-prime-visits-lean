module

public import PolynomialVisits.UpperMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A deterministic multiplicity budget on the support of the arithmetic law -/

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

def BoundedValues {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B : ℝ) :=
  ∀ z ∈ E, Good P s z ∧ ∀ i, ((value P s z i).natAbs:ℝ) ≤ exp (L*B)

theorem powers_le (hp : ∀ p ∈ T, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ T, p ^ n.factorization p ≤ n := by
  let f (p : ℕ) := p ^ n.factorization p
  have he : ∏ p ∈ n.primeFactors ∪ T, f p = n := by
    refine (prod_subset subset_union_left ?_).symm.trans (Nat.prod_primeFactors_pow_factorization hn).symm
    intro p h₁ h₂
    have hh := hp p ((mem_union.mp h₁).resolve_left h₂)
    have hd : ¬p ∣ n := fun h ↦ h₂ (Nat.mem_primeFactors.mpr ⟨hh,h,hn⟩)
    simp [f,Nat.factorization_eq_zero_of_not_dvd hd]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    ((prod_dvd_prod_of_subset T (n.primeFactors ∪ T) f subset_union_right).trans he.dvd)

theorem multiplicity_bound (hl : 0 < L) (hu : 0 < u₀)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, L/u₀ ≤ log p)
    {n : ℕ} (hn : n ≠ 0) (hV : (n:ℝ) ≤ exp (L*B)) :
    ∑ p : T, (n.factorization p:ℝ) ≤ B*u₀ := by
  have hw : (∏ p ∈ T, (p:ℝ) ^ n.factorization p) ≤ n := by
    exact_mod_cast (powers_le hp hn)
  have he : ∀ p ∈ T, (0:ℝ) < (p:ℝ)^n.factorization p :=
    fun p h ↦ pow_pos (Nat.cast_pos.mpr (hp p h).pos) _
  have hx := (log_le_iff_le_exp (prod_pos he)).mpr (hw.trans hV)
  rw [log_prod (fun p h ↦ (he p h).ne')] at hx
  have hh : (∑ p ∈ T, (n.factorization p:ℝ)) * (L/u₀) ≤ L*B := by
    rw [sum_mul]
    exact le_trans (sum_le_sum (fun p h ↦ by
      rw [log_pow]; exact mul_le_mul_of_nonneg_left (hb _ h) (Nat.cast_nonneg _))) hx
  rw [sum_subtype T (p := (· ∈ T)) (fun _ ↦ Iff.rfl)] at hh
  exact le_of_mul_le_mul_right (hh.trans_eq (by field_simp)) (div_pos hl hu)

def volume (a : T → ι → ℕ) := ∑ p : T, ∑ i, (a p i:ℝ)

theorem volume_le_height (a : T → ι → ℕ) :
    volume a ≤ Fintype.card ι * height a := by
  rw [height,mul_sum,volume]
  refine sum_le_sum fun p _ ↦ ?_
  have h (i : ι) : (a p i:ℝ) ≤ high (a p) :=
    Nat.cast_le.mpr (le_sup (f := a p) (mem_univ i))
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ ↦ h i)

theorem BoundedValues.volume_le (H : BoundedValues P s E L B)
    (hl : 0 < L) (hu : 0 < u₀) (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, L/u₀ ≤ log p)
    (hz : z ∈ E) :
    volume (listing P s T z) ≤ Fintype.card ι * (B*u₀) := by
  rw [volume,sum_comm]
  have hi (i : ι) := multiplicity_bound hl hu hp hb
    (Int.natAbs_ne_zero.mpr ((H z hz).1 i)) ((H z hz).2 i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,listing,order] using
    sum_le_sum (s := univ) (fun i _ ↦ hi i)

theorem BoundedValues.full_volume (H : BoundedValues P s E L B)
    (hl : 0 < L) (hz : z ∈ E) :
    volume (listing P s (observed L M B) z) ≤ Fintype.card ι * (B*exp M) := by
  refine H.volume_le hl (exp_pos _) (fun _ hp ↦ (mem_observed.mp hp).1) ?_ hz
  intro p hp
  rw [←log_cut]
  exact log_le_log (by unfold cutAt; positivity) (mem_observed.mp hp).2.1.le

end
end
end PolynomialVisits.Valuations
