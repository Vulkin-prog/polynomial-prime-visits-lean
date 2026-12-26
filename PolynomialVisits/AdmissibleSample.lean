module

public import PolynomialVisits.SievedPrimes
public import PolynomialVisits.SieveThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the deleted zeros on any integer interval -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}

def sample {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ) :=
  (range N).filter (Good P s)

def totalDegree (P : ι → ℤ[X]) := ∑ i, (P i).natDegree

omit [Fintype ι] in
theorem sample_sub (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ) :
    sample P s N ⊆ range N := filter_subset _ _

theorem deleted_le (H : Family P) (s : ι → ℤ) (N : ℕ) :
    (range N \ sample P s N).card ≤ totalDegree P := by
  let R (i : ι) := (range N).filter fun z ↦ value P s z i = 0
  have he : range N \ sample P s N ⊆ univ.biUnion R := by
    intro z hz
    obtain ⟨hl,hu⟩ := Finset.mem_sdiff.mp hz
    have hg : ¬Good P s z := fun h ↦ hu (mem_filter.mpr ⟨hl,h⟩)
    unfold Good at hg
    push Not at hg
    obtain ⟨i,hi⟩ := hg
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hl,hi⟩⟩
  refine (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro i _
  have hn := ne_zero_of_natDegree_gt (H.degree i)
  refine le_trans (b := (P i).roots.toFinset.card)
    (card_le_card_of_injOn (fun z : ℕ ↦ (z:ℤ)+s i) ?_ ?_)
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
  · exact fun z hz ↦ Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (mem_filter.mp hz).2)
  exact fun _ _ _ _ h ↦ Int.ofNat_inj.mp (add_right_cancel h)

structure Scale (P : ι → ℤ[X]) (C σ L : ℝ) (K : ℕ) : Prop where
  family : Family P
  roots : RootLimit P C
  threshold : 2*C ≤ K
  positive : 0 < σ
  length : 2 ≤ L
  log_length : 1 ≤ log L
  base : 2 ≤ exp (σ*L/10)
  small : (smallModulus K:ℝ) ≤ exp (σ*L/30)
  zeros : (totalDegree P:ℝ)+1 ≤ exp (σ*L/20)

theorem Scale.sample_size (h : Scale P C σ L K) (hn : exp (σ*L) ≤ (N:ℝ))
    (s : ι → ℤ) :
    exp (9*σ*L/10) ≤ ((sample P s N).card:ℝ) := by
  have hσ := h.positive
  have hl := h.length
  have hd := Nat.cast_le (α := ℝ) |>.mpr (deleted_le h.family s N)
  have he := card_sdiff_add_card_eq_card (sample_sub P s N)
  rw [card_range] at he
  have h₁ : ((range N \ sample P s N).card:ℝ) ≤ exp (9*σ*L/10) := by
    refine hd.trans (le_trans (le_trans (le_add_of_nonneg_right zero_le_one) h.zeros)
      (exp_le_exp.mpr ?_))
    linarith [mul_pos hσ (by linarith : 0 < L)]
  have h₂ : 2 * exp (9*σ*L/10) ≤ N := by
    refine le_trans (mul_le_mul_of_nonneg_right h.base (exp_pos _).le) ?_
    rw [←exp_add,show σ*L/10+9*σ*L/10=σ*L by ring]
    exact hn
  have h₃ : ((range N \ sample P s N).card:ℝ) + (sample P s N).card = N := by
    exact_mod_cast he
  linarith

theorem scale_eventually (H : Family P) (hσ : 0 < σ) :
    ∃ (C : ℝ) (K : ℕ), ∀ᶠ L : ℝ in atTop, Scale P C σ L K := by
  obtain ⟨C,hC⟩ := limit_exists H
  let K := ⌈2*C⌉₊
  have he (k : ℝ) (hk : 0 < k) : Tendsto (fun L : ℝ ↦ exp (σ*L/k)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop hσ).atTop_div_const hk)
  refine ⟨C,K,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (he 10 (by norm_num)).eventually (eventually_ge_atTop 2),
    (he 30 (by norm_num)).eventually (eventually_ge_atTop (smallModulus K:ℝ)),
    (he 20 (by norm_num)).eventually (eventually_ge_atTop ((totalDegree P:ℝ)+1))] with
    L h₁ h₂ h₃ h₄ h₅
  exact ⟨H,hC,Nat.le_ceil _,hσ,h₁,h₂,h₃,h₄,h₅⟩

end
end
end PolynomialVisits.Valuations
