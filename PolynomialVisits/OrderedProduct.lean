module

public import PolynomialVisits.GapIndex
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distinct times and the price of repeated visits -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
variable {s : Finset ℕ} {x : ℕ → ℝ} {R : ℝ} {q T : ℕ}

def distinctSum (s : Finset ℕ) (q : ℕ) (x : ℕ → ℝ) :=
  ∑ t ∈ powersetCard q s, ∏ i ∈ t, x i

theorem distinct_ordered (T q : ℕ) (x : ℕ → ℝ) :
    distinctSum (Icc 1 T) q x = ∑ t ∈ ordered q T, ∏ i, x (t i) := by
  symm
  refine sum_bij' (fun t _ ↦ univ.image t)
    (fun s hs ↦ s.orderEmbOfFin (mem_powersetCard.mp hs).2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hp,hm⟩ := mem_ordered.mp ht
    rw [mem_powersetCard,card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]
    exact ⟨image_subset_iff.mpr fun i _ ↦ mem_Icc.mpr (hp i),rfl⟩
  · intro s hs
    obtain ⟨hb,hc⟩ := mem_powersetCard.mp hs
    exact mem_ordered.mpr ⟨fun i ↦ mem_Icc.mp (hb (orderEmbOfFin_mem s hc i)),
      (s.orderEmbOfFin hc).strictMono⟩
  · intro t ht
    exact (orderEmbOfFin_unique _ (fun i ↦ mem_image_of_mem t (mem_univ i))
      (mem_ordered.mp ht).2).symm
  · intro s hs
    exact image_orderEmbOfFin_univ _ _
  · intro t ht
    exact (prod_image (mem_ordered.mp ht).2.injective.injOn).symm

/-- Adjoin a distinguished new time, or erase the marked time in the inverse map. -/
theorem next_distinct (s : Finset ℕ) (q : ℕ) (x : ℕ → ℝ) :
    ∑ t ∈ powersetCard q s, (∑ j ∈ s \ t, x j) * (∏ i ∈ t, x i) =
      (q+1:ℝ) * distinctSum s (q+1) x := by
  have he : (q+1:ℝ) * distinctSum s (q+1) x =
      ∑ t ∈ powersetCard (q+1) s, ∑ _j ∈ t, ∏ i ∈ t, x i := by
    rw [distinctSum,mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ht).2]
    push_cast
    rfl
  rw [he]
  simp only [sum_mul]
  rw [sum_sigma' _ (fun t ↦ s \ t) (fun t j ↦ x j * ∏ i ∈ t, x i),
    sum_sigma' _ (fun t ↦ t) (fun t _ ↦ ∏ i ∈ t, x i)]
  refine sum_bij' (fun p _ ↦ ⟨insert p.2 p.1,p.2⟩)
    (fun p _ ↦ ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t,j⟩ hp
    obtain ⟨ht,hj⟩ := mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha hs,
      (card_insert_of_notMem hb).trans (congrArg Nat.succ hc)⟩,mem_insert_self ..⟩
  · rintro ⟨t,j⟩ hp
    obtain ⟨ht,hj⟩ := mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans hs,by
      change #(t.erase j) = q
      rw [card_erase_of_mem hj,hc,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨hs hj,notMem_erase j t⟩⟩
  · rintro ⟨t,j⟩ hp
    dsimp
    rw [erase_insert ((mem_sdiff.mp (mem_sigma.mp hp).2).2)]
  · rintro ⟨t,j⟩ hp
    dsimp
    rw [insert_erase (mem_sigma.mp hp).2]
  · intro p hp
    exact (prod_insert (mem_sdiff.mp (mem_sigma.mp hp).2).2).symm

def distinctTotal (s : Finset ℕ) (q : ℕ) (x : ℕ → ℝ) :=
  (q.factorial:ℝ) * distinctSum s q x

@[simp] theorem distinctTotal_zero (s : Finset ℕ) (x : ℕ → ℝ) :
    distinctTotal s 0 x = 1 := by simp [distinctTotal,distinctSum]

theorem distinct_step (q : ℕ) (hp : ∀ i ∈ s, 0 ≤ x i) (hb : ∀ i ∈ s, x i ≤ R) :
    let a := (∑ i ∈ s, x i) * distinctTotal s q x - distinctTotal s (q+1) x
    0 ≤ a ∧ a ≤ (q:ℝ) * R * distinctTotal s q x := by
  dsimp only
  have he : (∑ i ∈ s, x i) * distinctTotal s q x - distinctTotal s (q+1) x =
      (q.factorial:ℝ) * ∑ t ∈ powersetCard q s, (∑ i ∈ t, x i) * (∏ i ∈ t, x i) := by
    unfold distinctTotal
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (q+1:ℝ),
      mul_assoc,← next_distinct,mul_left_comm,← mul_sub]
    congr 1
    rw [distinctSum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [← sub_mul,← sum_sdiff (mem_powersetCard.mp ht).1,add_sub_cancel_left]
  rw [he]
  have hx : ∀ t ∈ powersetCard q s, 0 ≤ ∏ i ∈ t, x i :=
    fun _ ht ↦ prod_nonneg fun i hi ↦ hp i ((mem_powersetCard.mp ht).1 hi)
  constructor
  · exact mul_nonneg (by positivity) (sum_nonneg fun t ht ↦
      mul_nonneg (sum_nonneg fun i hi ↦ hp i ((mem_powersetCard.mp ht).1 hi)) (hx t ht))
  · rw [distinctTotal,mul_left_comm ((q:ℝ)*R),distinctSum,Finset.mul_sum _ _ ((q:ℝ)*R)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht ↦
      mul_le_mul_of_nonneg_right ?_ (hx t ht)) (by positivity)
    calc
      _ ≤ ∑ _i ∈ t, R := sum_le_sum fun i hi ↦ hb i ((mem_powersetCard.mp ht).1 hi)
      _ = _ := by rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ht).2]

theorem distinct_le_pow (q : ℕ) (hp : ∀ i ∈ s, 0 ≤ x i) (hb : ∀ i ∈ s, x i ≤ R) :
    distinctTotal s q x ≤ (∑ i ∈ s, x i)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ']
    exact (sub_nonneg.mp (distinct_step q hp hb).1).trans
      (mul_le_mul_of_nonneg_left ih (sum_nonneg hp))

/-- The diagonal contribution is at most one pair collision for each pair of positions. -/
theorem repeated_le (q : ℕ) (hp : ∀ i ∈ s, 0 ≤ x i) (hb : ∀ i ∈ s, x i ≤ R)
    (hR : 0 ≤ R) :
    (∑ i ∈ s, x i)^(q+1) - distinctTotal s (q+1) x ≤
      (q:ℝ) * (q+1) / 2 * R * (∑ i ∈ s, x i)^q := by
  induction q with
  | zero =>
    have h := (distinct_step 0 hp hb).2
    simpa using h
  | succ q ih =>
    have hi := mul_le_mul_of_nonneg_left ih (sum_nonneg hp)
    have hj := (distinct_step (q+1) hp hb).2.trans
      (mul_le_mul_of_nonneg_left (distinct_le_pow _ hp hb) (by positivity))
    push_cast at hj ⊢
    rw [pow_succ _ (q+1)]
    rw [pow_succ _ q] at hi hj ⊢
    linarith

end Occupation

end
end
end PolynomialVisits
