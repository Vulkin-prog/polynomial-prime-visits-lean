module

public import PolynomialVisits.RoughSetting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison on each divisibility class -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open Relative
variable {η C A δ : ℝ} {d p K : ℕ} {g : ℕ → ℝ}

def signed (P : ℤ[X]) (x : ℝ) (j : ℕ) (g : ℕ → ℝ) (n : ℕ) :=
  ∏ p ∈ early x j, g ((sizeValue P n).factorization p)

theorem signed_eq (P : ℤ[X]) (x : ℝ) (j n : ℕ) (g : ℕ → ℝ) :
    signed P x j g (origin x n) =
      productTest g (listing (singlePoly P) (shiftsAt x) (early x j) n) := by
  rw [signed,prod_subtype (early x j) (p := (· ∈ early x j)) (fun _ ↦ Iff.rfl),productTest]
  exact prod_congr rfl fun p _ ↦ by simp [listing,Valuations.order,eval_origin,sizeValue]

theorem divides_eq (hd : d ≠ 0) (hn : P.eval (origin x n:ℤ) ≠ 0) :
    flag (d ∣ sizeValue P (origin x n)) = extra (singlePoly P) (shiftsAt x) d n := by
  have he : sizeValue P (origin x n) ≠ 0 := Int.natAbs_ne_zero.mpr hn
  rw [extra,prod_flag,←Nat.factorization_prime_le_iff_dvd hd he]
  apply congrArg flag
  refine propext ⟨?_,?_⟩
  · intro h p hp
    have hh := (Nat.mem_primeFactors.mp hp).1
    refine ⟨(),?_⟩
    rw [eval_origin,←Nat.cast_pow,← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact (hh.pow_dvd_iff_le_factorization he).mpr (h _ hh)
  intro h p hp
  by_cases hh : p ∣ d
  · obtain ⟨i,hi⟩ := h p (Nat.mem_primeFactors.mpr ⟨hp,hh,hd⟩)
    rw [eval_origin,←Nat.cast_pow,← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hi
    exact (hp.pow_dvd_iff_le_factorization he).mp hi
  simp [Nat.factorization_eq_zero_of_not_dvd hh]

theorem reindex_real (x : ℝ) (f : ℕ → ℝ) :
    average (range (dyad x).card) (f ∘ origin x) = average (dyad x) f := by
  rw [average,average,card_range]
  refine congrArg (· / ((dyad x).card:ℝ)) (sum_bij' (fun a _ ↦ origin x a)
    (fun n _ ↦ n - ⌊x⌋₊ - 1) (fun _ h ↦ in_interval h) ?_ ?_ ?_ (fun _ _ ↦ rfl))
  · intro n h
    rw [dyad,mem_Ioc] at h
    rw [dyad,Nat.card_Ioc,mem_range]
    omega
  · intro a _
    unfold origin
    omega
  intro n h
  rw [dyad,mem_Ioc] at h
  unfold origin
  omega

def portion (P : ℤ[X]) (x : ℝ) (j d : ℕ) (g : ℕ → ℝ) :=
  average (dyad x) (fun n ↦ flag (d ∣ sizeValue P n) * signed P x j g n)

theorem portion_eq (hd : d ≠ 0) (hn : ∀ n ∈ dyad x, P.eval (n:ℤ) ≠ 0)
    (j : ℕ) (g : ℕ → ℝ) :
    portion P x j d g =
      average (sample (singlePoly P) (shiftsAt x) (dyad x).card) (fun n ↦
        extra (singlePoly P) (shiftsAt x) d n *
          productTest g (listing (singlePoly P) (shiftsAt x) (early x j) n)) := by
  rw [portion,←reindex_real,sample_eq hn,average,average]
  congr 1
  refine sum_congr rfl fun n h ↦ ?_
  simp only [Function.comp_apply,divides_eq hd (hn _ (in_interval h)),signed_eq]

def fee (C : ℝ) (d : ℕ) := C^d.primeFactors.card / d

theorem portion_bound (hP : Regular P) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ x : ℝ in atTop, ∀ d : ℕ, d ≠ 0 →
      rough x j d → (d:ℝ) ≤ x^(1-η) → ∀ g, SignedTest g →
      |portion P x j d g| ≤ 36 * loss (η/2000) (exp j) * fee C d := by
  obtain ⟨C,K,hs⟩ := scale_eventually hP.family hη
  obtain ⟨_,h⟩ := hs.exists
  refine ⟨C,h.roots.pos,?_⟩
  have ht := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (sieveThreshold C (η/2000)))] with j hj
  let δ := loss (η/2000) (exp j)
  have hδ : 0 < δ := exp_pos _
  filter_upwards [eventually_gt_atTop (0:ℝ),eventual_value hP.ne,long_room hη,
    tendsto_log_atTop.eventually hs,ratio_room j,balance_small hP j h.roots hδ]
    with x hx hn hd hsc hl hb
  intro d hd' hr he g hg
  rw [portion_eq hd' hn]
  have hp : ∀ p ∈ early x j, p.Prime := fun p hp ↦ ((mem_early hx).mp hp).1
  obtain ⟨hf,ha⟩ := extra_period (singlePoly P) (shiftsAt x) hd'
  have hw := hsc.long_test (N := (dyad x).card) (u₀ := exp j) hj hl hp
    (fun p hh ↦ early_bound hx hh) hf (fun p hh ↦ rough_disjoint hx hd' hr hh) (shiftsAt x)
    (by rw [sample_eq hn,card_range];exact hd d he) hg.product (h.roots.balance_law hp hg _)
  have hm := hf.density_nonneg
  have hq := h.roots.divisor (shiftsAt x) hd'
  have hc := mul_le_mul_of_nonneg_left (hb g hg) hm
  rw [←abs_of_nonneg hm,←abs_mul] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by unfold loss;positivity))
  rw [←ha]
  rw [abs_of_nonneg hm] at hc
  change _ ≤ 36 * δ * _
  unfold δ at *
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hw).1,(abs_le.mp hc).1],
    by linarith [(abs_le.mp hw).2,(abs_le.mp hc).2]⟩)

end Signs

end
end
end PolynomialVisits
