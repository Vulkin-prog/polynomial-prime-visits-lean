module

public import PolynomialVisits.CountableMass
public import PolynomialVisits.SievedPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local residue probabilities sum to one on the full valuation lattice -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}

def cube (ι : Type*) [Fintype ι] (k : ℕ) :=
  Fintype.piFinset (fun _ : ι ↦ range k)

theorem mem_cube (hk : 0 < k) : u ∈ cube ι k ↔ high u < k := by
  rw [cube,Fintype.mem_piFinset,high,Finset.sup_lt_iff (show (⊥:ℕ) < k from hk)]
  simp

theorem cube_cofinal (V : Finset (ι → ℕ)) : ∃ k, V ⊆ cube ι k :=
  ⟨V.sup high+1,fun _ hu ↦ (mem_cube (Nat.succ_pos _)).mpr (Nat.lt_succ_iff.mpr (le_sup hu))⟩

theorem density_multiple (h : Period d f) (hn : 0 < N) (hd : d ∣ N) :
    density N f = density d f := by
  obtain ⟨a,rfl⟩ := hd
  rw [density,mul_comm d,h.full,mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (by rw [mul_comm];exact hn.ne')

theorem cube_partition (hp : p.Prime) (hk : 0 < k) (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ) :
    (∑ u ∈ cube ι k, flag (Cell P s p u z)) + flag (AtLeast P s p k z) = 1 := by
  by_cases hg : Good P s z
  · simp only [cell_iff hp hg,atLeast_iff hp hg hk,flag]
    rw [sum_ite_eq]
    by_cases h : k ≤ high (order P s z p) <;> simp [mem_cube hk,not_lt,h]
  have he : AtLeast P s p k z := by
    unfold Good at hg
    push Not at hg
    obtain ⟨i,hi⟩ := hg
    exact ⟨i,by rw [hi]; exact dvd_zero _⟩
  have hh (u : ι → ℕ) : ¬ Cell P s p u z := fun h ↦ hg (cell_good h)
  simp [flag,he,hh]

theorem exact_nonneg (hp : p.Prime) (P : ι → ℤ[X]) (s : ι → ℤ) (u : ι → ℕ) :
    0 ≤ exactMass P s p u := (exact_period hp.pos P s u).density_nonneg

theorem cube_mass (hp : p.Prime) (hk : 0 < k) (P : ι → ℤ[X]) (s : ι → ℤ) :
    ∑ u ∈ cube ι k, exactMass P s p u = 1 - upperMass P s p k := by
  have ht : ∑ u ∈ cube ι k, exactMass P s p u =
      ∑ u ∈ cube ι k, density (p^k) (fun z ↦ flag (Cell P s p u z)) := by
    refine sum_congr rfl fun u hu ↦ ?_
    exact (density_multiple (exact_period hp.pos P s u) (pow_pos hp.pos _)
      (pow_dvd_pow _ ((mem_cube hk).mp hu))).symm
  rw [ht,eq_sub_iff_add_eq,upperMass]
  unfold density
  rw [←sum_div,sum_comm,←add_div,←sum_add_distrib]
  simp_rw [cube_partition hp hk P s]
  rw [sum_const,card_range,nsmul_eq_mul,mul_one,div_self (Nat.cast_ne_zero.mpr
    (pow_ne_zero _ hp.ne_zero))]

theorem RootLimit.exact_law (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ) :
    HasSum (exactMass P s p) 1 := by
  refine box_limit (E := cube ι) (exact_nonneg hp P s) ?_ cube_cofinal ?_
  · intro l k hl u hu
    exact Fintype.mem_piFinset.mpr fun i ↦ range_mono hl (Fintype.mem_piFinset.mp hu i)
  have he : Tendsto (upperMass P s p) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_const_nhds (x := C)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < p by exact_mod_cast hp.one_lt))) ?_ ?_
    · exact Eventually.of_forall fun k ↦ (upper_period hp.pos P s k).density_nonneg
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact H.bound s hp hk
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub he
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (cube_mass hp hk P s).symm

theorem RootLimit.exact_le (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (V : Finset (ι → ℕ)) : ∑ u ∈ V, exactMass P s p u ≤ 1 := by
  have ht := H.exact_law hp s
  exact (ht.summable.sum_le_tsum V (fun u _ ↦ exact_nonneg hp P s u)).trans_eq ht.tsum_eq

theorem RootLimit.upper_finite (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (V : Finset (ι → ℕ)) (hk : 0 < k) :
    ∑ u ∈ V, exactMass P s p u * flag (k ≤ high u) ≤ C / (p:ℝ)^k := by
  let W := V.filter (fun u ↦ k ≤ high u)
  have he : (∑ u ∈ V, exactMass P s p u * flag (k ≤ high u)) =
      ∑ u ∈ W, exactMass P s p u := by simp [W,sum_filter,flag]
  rw [he]
  have hd : Disjoint (cube ι k) W := disjoint_left.mpr fun _ hu hw ↦
    ((mem_cube hk).mp hu).not_ge (mem_filter.mp hw).2
  have ht := H.exact_le hp s (cube ι k ∪ W)
  rw [sum_union hd,cube_mass hp hk] at ht
  exact (show (∑ u ∈ W, exactMass P s p u) ≤ upperMass P s p k by linarith).trans
    (H.bound s hp hk)

end
end
end PolynomialVisits.Valuations
