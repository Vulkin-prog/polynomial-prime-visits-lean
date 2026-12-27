module

public import PolynomialVisits.PriceSelection
public import PolynomialVisits.ActualMultiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Powers of distinct primes, log budget and proportional selection -/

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

variable {E : Finset ℕ} {v : ℕ → ι → ℕ} {z : ℕ}
  {e b : T → ℕ} (hp : ∀ p ∈ T, p.Prime)

def composePowers (e : T → ℕ) := ∏ p : T, p.val ^ e p

def maxima (a : T → ι → ℕ) := fun p ↦ high (a p)

include hp in
theorem compose_pos (e : T → ℕ) : 0 < composePowers e :=
  prod_pos fun p _ ↦ pow_pos (hp _ p.2).pos _

include hp in
theorem compose_log (e : T → ℕ) :
    log (composePowers e) = ∑ p : T, (e p:ℝ) * log p.val := by
  rw [composePowers,Nat.cast_prod,log_prod (fun p _ ↦
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp _ p.2).ne_zero))]
  exact sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow,log_pow]

include hp in
theorem compose_support (e : T → ℕ) :
    (composePowers e).primeFactors =
      (univ.filter (fun p ↦ e p ≠ 0)).image (fun p : T ↦ p.val) := by
  ext p
  constructor
  · intro hm
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨q,_,hq⟩ := ((Nat.prime_iff.mp hp').dvd_finsetProd_iff _).mp hd
    have hu := (Nat.prime_dvd_prime_iff_eq hp' (hp q q.2)).mp (hp'.dvd_of_dvd_pow hq)
    refine mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,?_⟩,hu.symm⟩
    intro he
    rw [he,pow_zero] at hq
    exact hp'.not_dvd_one hq
  · intro hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    refine Nat.mem_primeFactors.mpr ⟨hp _ q.2,?_,(compose_pos hp e).ne'⟩
    refine ((Nat.prime_iff.mp (hp _ q.2)).dvd_finsetProd_iff _).mpr
      ⟨q,mem_univ _,?_⟩
    exact dvd_pow_self _ (mem_filter.mp hq).2

include hp in
theorem compose_subset (e : T → ℕ) : (composePowers e).primeFactors ⊆ T := by
  rw [compose_support hp]
  exact image_subset_iff.mpr fun p _ ↦ p.2

omit [Fintype ι] in
theorem log_value_sum (hp : ∀ p ∈ T, p.Prime) {n : ℕ} (hn : n ≠ 0)
    (hV : (n:ℝ) ≤ exp (L*B)) :
    ∑ p : T, (n.factorization p:ℝ) * log p.val ≤ L * B := by
  have hh : composePowers (fun p : T ↦ n.factorization p) ≤ n := by
    unfold composePowers
    exact (prod_attach T (fun p ↦ p ^ n.factorization p)).trans_le (powers_le hp hn)
  rw [←compose_log hp (fun p : T ↦ n.factorization p)]
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr (compose_pos hp _))).mpr
    ((Nat.cast_le.mpr hh).trans hV)

include hp in
theorem BoundedValues.maxima_logs (H : BoundedValues P s E L B) (hz : z ∈ E) :
    ∑ p : T, (maxima (listing P s T z) p:ℝ) * log p.val ≤ Fintype.card ι * (L*B) := by
  have hi (i : ι) := log_value_sum hp
    (Int.natAbs_ne_zero.mpr ((H z hz).1 i)) ((H z hz).2 i)
  have he := sum_le_sum (s := univ) (fun i _ ↦ hi i)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at he
  refine le_trans (sum_le_sum fun p _ ↦ ?_) he
  rw [←sum_mul]
  have hl := log_nonneg (show (1:ℝ) ≤ p.val by exact_mod_cast (hp _ p.2).pos)
  apply mul_le_mul_of_nonneg_right _ hl
  rw [←Nat.cast_sum]
  apply Nat.cast_le.mpr
  exact Finset.sup_le fun i _ ↦ single_le_sum (f := fun i ↦
    (value P s z i).natAbs.factorization p.val) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

theorem compose_dvd (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ) (e : T → ℕ)
    (he : e ≤ maxima (listing P s T z)) :
    composePowers e ∣ cost T (order P s z) := by
  rw [cost,←prod_attach T]
  exact prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow _ (he p)

include hp in
theorem BoundedValues.choose_divisor (H : BoundedValues P s E L B)
    (hz : z ∈ E) (hL : 0 < L) (hσ : 0 < σ)
    (hr : 1 ≤ r) (hb : 4 * Fintype.card ι * B ≤ σ * r) (hA : 0 ≤ A) (hR : 0 ≤ R) :
    ∃ e : T → ℕ, composePowers e ∣ cost T (order P s z) ∧
      (composePowers e:ℝ) ≤ exp (σ*L/4) ∧
      chargeList A R (maxima (listing P s T z)) / r ≤
        chargeList A R e + (A+R) := by
  let f := maxima (listing P s T z)
  have hr' := zero_lt_one.trans_le hr
  have he : 1/r * (∑ p : T, (f p:ℝ) * log p.val) ≤ σ*L/4 := by
    rw [one_div,inv_mul_le_iff₀ hr']
    refine (H.maxima_logs hp hz).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb hL.le]
  obtain ⟨e,he,hp',hv⟩ := select_copies (fun p : T ↦ log p.val) f
    (fun p ↦ log_nonneg (by exact_mod_cast (hp _ p.2).pos)) hA hR
    (by positivity) (div_le_self zero_le_one hr) he
  refine ⟨e,compose_dvd P s z e he,?_,?_⟩
  · rw [←log_le_iff_le_exp (Nat.cast_pos.mpr (compose_pos hp _)),compose_log hp]
    exact hp'
  rw [div_eq_inv_mul]
  rwa [one_div] at hv

end Valuations

end
end
end PolynomialVisits
