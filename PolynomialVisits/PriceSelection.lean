module

public import PolynomialVisits.TiltedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fractional divisor budget with only one lost item -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
/-- Any size budget retains its proportional share of the total value,
up to the value of one item. The proof uses an item of at least average
efficiency. It does not have to sort the items or assume distinct prices. -/
theorem select_weighted {α : Type*} (p v : α → ℝ) (s : Finset α)
    {V : ℝ} (_hV : 0 ≤ V) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ V)
    {A : ℝ} (ha : 0 ≤ A) (hs : A ≤ ∑ i ∈ s, p i) :
    ∃ t ⊆ s, ∑ i ∈ t, p i ≤ A ∧
      A * (∑ i ∈ s, v i) ≤ (∑ i ∈ s, p i) * ((∑ i ∈ t, v i) + V) := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · exact ⟨∅,empty_subset _,by simpa using ha,by simp [h]⟩
    let P := ∑ i ∈ s, p i
    let U := ∑ i ∈ s, v i
    have hu : 0 ≤ U := sum_nonneg fun i hi ↦ (hv i hi).1
    have hP : 0 ≤ P := ha.trans hs
    have he : ∑ i ∈ s, p i * U ≤ ∑ i ∈ s, P * v i := by
      rw [←sum_mul,←mul_sum]
    obtain ⟨i,hi,hb⟩ := exists_le_of_sum_le h he
    by_cases h' : A ≤ p i
    · refine ⟨∅,empty_subset _,by simpa using ha,?_⟩
      rw [sum_empty,zero_add]
      exact ((mul_le_mul_of_nonneg_right h' hu).trans hb).trans
        (mul_le_mul_of_nonneg_left (hv i hi).2 hP)
    have hc : 0 < A - p i := sub_pos.mpr (lt_of_not_ge h')
    have h₁ : ∑ j ∈ s.erase i, p j = P - p i :=
      eq_sub_of_add_eq (sum_erase_add s p hi)
    have h₂ : ∑ j ∈ s.erase i, v j = U - v i :=
      eq_sub_of_add_eq (sum_erase_add s v hi)
    have hB : A - p i ≤ P - p i := sub_le_sub_right hs _
    obtain ⟨t,ht,htp,htv⟩ := ih (s.erase i) (erase_ssubset hi)
      (fun j hj ↦ hp j (mem_erase.mp hj).2) (fun j hj ↦ hv j (mem_erase.mp hj).2)
      hc.le (by rw [h₁]; exact hB)
    have hn : i ∉ t := fun hh ↦ notMem_erase i s (ht hh)
    refine ⟨insert i t,insert_subset hi (ht.trans (erase_subset ..)),?_,?_⟩
    · rw [sum_insert hn]
      linarith
    rw [sum_insert hn]
    rw [h₁,h₂] at htv
    change A * U ≤ P * _
    apply le_of_mul_le_mul_left _ (hc.trans_le hB)
    linarith only [mul_le_mul_of_nonneg_left htv hP,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (show A ≤ P from hs))]

theorem priced_fraction {α : Type*} (p v : α → ℝ) (s : Finset α)
    {V : ℝ} (hV : 0 ≤ V) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ V)
    {A r : ℝ} (ha : 0 ≤ A) (hr : r ≤ 1) (hs : r * (∑ i ∈ s, p i) ≤ A) :
    ∃ t ⊆ s, ∑ i ∈ t, p i ≤ A ∧ r * (∑ i ∈ s, v i) ≤ (∑ i ∈ t, v i) + V := by
  have hn := sum_nonneg (s := s) (f := v) (fun i hi ↦ (hv i hi).1)
  rcases le_or_gt (∑ i ∈ s, p i) A with h|h
  · exact ⟨s,Subset.rfl,h,(mul_le_of_le_one_left hn hr).trans (le_add_of_nonneg_right hV)⟩
  obtain ⟨t,ht,htp,htv⟩ := select_weighted p v s hV hp hv ha h.le
  refine ⟨t,ht,htp,le_of_mul_le_mul_left ?_ (ha.trans_lt h)⟩
  linarith only [mul_le_mul_of_nonneg_right hs hn,htv]

/-- A bonus for the first copy and a fixed value for every copy. -/
def premium (A R : ℝ) (n : ℕ) := A * n + if n = 0 then 0 else R

def chargeList {α : Type*} [Fintype α] (A R : ℝ) (a : α → ℕ) :=
  ∑ p, premium A R (a p)

theorem premium_items (A R : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (A + if i = 0 then R else 0) = premium A R n := by
  by_cases hn : n = 0
  · simp [hn,premium]
  have hi := Nat.pos_of_ne_zero hn
  simp [sum_add_distrib,hi,premium,hn,mul_comm]

theorem premium_subset {A R : ℝ} (hR : 0 ≤ R) (s : Finset ℕ) :
    ∑ i ∈ s, (A + if i = 0 then R else 0) ≤ premium A R s.card := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm,premium]
  apply add_le_add_right
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  rw [ite_eq_right h.card_pos.ne']
  by_cases hh : 0 ∈ s <;> simp [hh,hR]

theorem select_copies {α : Type*} [Fintype α] (p : α → ℝ) (a : α → ℕ)
    (hp : ∀ i, 0 ≤ p i) {A R B r : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hb : 0 ≤ B) (hr : r ≤ 1) (hs : r * (∑ i, (a i:ℝ) * p i) ≤ B) :
    ∃ b : α → ℕ, b ≤ a ∧ (∑ i, (b i:ℝ) * p i) ≤ B ∧
      r * chargeList A R a ≤ chargeList A R b + (A+R) := by
  let Z := Sigma (fun _ : α ↦ ℕ)
  let T : Finset Z := univ.sigma fun i ↦ range (a i)
  let c (z : Z) := p z.1
  let v (z : Z) := A + if z.2 = 0 then R else 0
  have hh (z) (_ : z ∈ T) : 0 ≤ v z ∧ v z ≤ A+R := by
    unfold v
    split <;> constructor <;> linarith
  have ht : r * (∑ z ∈ T, c z) ≤ B := by
    rw [sum_sigma]
    simpa only [c,sum_const,card_range,nsmul_eq_mul] using! hs
  obtain ⟨U,hU,hc,hv⟩ := priced_fraction c v T (add_nonneg hA hR)
    (fun z _ ↦ hp _) hh hb hr ht
  let F (i : α) := (range (a i)).filter (fun j ↦ (⟨i,j⟩ : Z) ∈ U)
  have he : U = univ.sigma (fun i ↦ F i) := by
    rw [show univ.sigma (fun i ↦ F i) = T.filter (fun z ↦ z ∈ U) from
      (filter_sigma univ (fun i ↦ range (a i)) (fun z ↦ z ∈ U)).symm]
    ext z
    simp only [mem_filter,and_iff_right_of_imp (show z ∈ U → z ∈ T from fun hz ↦ hU hz)]
  refine ⟨fun i ↦ (F i).card,fun i ↦ (card_filter_le _ _).trans (card_range _).le,?_,?_⟩
  · rw [he,sum_sigma] at hc
    simpa only [c,sum_const,nsmul_eq_mul] using hc
  have ha : ∑ z ∈ T, v z = chargeList A R a := by
    rw [sum_sigma]
    exact sum_congr rfl fun i _ ↦ premium_items A R (a i)
  rw [ha,he,sum_sigma] at hv
  refine hv.trans (add_le_add_left ?_ _)
  exact sum_le_sum fun i _ ↦ premium_subset hR (F i)

end Valuations

end
end
end PolynomialVisits
