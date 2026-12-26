module

public import PolynomialVisits.ArrayProcess
public import PolynomialVisits.DisjointBlocks

/-! # Joint independence over every disjoint family of prime bands -/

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

open MeasureTheory ProbabilityTheory

variable {κ : Type*}

def block {ι : Type*} (T : Finset W) (z : Space ι W) := ∑ p ∈ T, z.2.2 p

omit [Fintype ι] in
theorem poissonAt_eq (L t : ℝ) (z : Space ι W) : poissonAt L t z = block (active W L t) z := by
  funext i
  rw [poissonAt,sitesAt,block,Finset.sum_apply,active,sum_filter]

theorem WithCounts.independent_bands (G : WithCounts R) (h : RootLimit P C)
    (S : κ → Finset W) (hd : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    iIndepFun (fun i ↦ block (ι := ι) (S i)) G.measure := by
  let Z (p : W) (z : Space ι W) := z.2.2 p
  let V (p : W) := Measure.pi (rateGrid P p)
  have he (p : W) : HasLaw (Z p) (V p) G.measure :=
    (measurePreserving_eval V p).hasLaw.comp (G.grid h)
  have hi : iIndepFun Z G.measure := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun p ↦ (he p).aemeasurable)).mpr
    simp_rw [fun p ↦ (he p).map_eq]
    exact (G.grid h).map_eq
  have hh := independent_blocks hi (fun _ ↦ Measurable.of_discrete) S hd
  have hv := hh.comp (fun i (u : S i → ι → ℕ) ↦ ∑ p, u p) (fun _ ↦ Measurable.of_discrete)
  convert! hv using 1
  funext i z
  exact (sum_attach (S i) z.2.2).symm

/-- All disjoint time intervals carry jointly independent vector increments,
even when the prime sets are empty. -/
theorem WithCounts.independent_increments (G : WithCounts R) (h : RootLimit P C)
    (hl : 0 < L) (a b : κ → ℝ)
    (hd : Pairwise fun i j ↦ b i ≤ a j ∨ b j ≤ a i) :
    iIndepFun (fun i (z : Space ι W) ↦ poissonAt L (b i) z - poissonAt L (a i) z) G.measure := by
  let S (i : κ) := active W L (b i) \ active W L (a i)
  have hf : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases hd hij with hh|hh
    · exact (mem_sdiff.mp hq).2 (active_mono W hl hh (mem_sdiff.mp hp).1)
    exact (mem_sdiff.mp hp).2 (active_mono W hl hh (mem_sdiff.mp hq).1)
  convert! G.independent_bands h S hf using 1
  funext i z k
  rw [Pi.sub_apply,poissonAt_eq,poissonAt_eq]
  unfold block S
  simp only [Finset.sum_apply]
  rcases le_total (a i) (b i) with hab|hab
  · have he := sum_sdiff (active_mono W hl hab) (f := fun p ↦ z.2.2 p k)
    omega
  · rw [sdiff_eq_empty_iff_subset.mpr (active_mono W hl hab),sum_empty]
    exact Nat.sub_eq_zero_of_le (sum_le_sum_of_subset (active_mono W hl hab))

end
end
end PolynomialVisits.Valuations
