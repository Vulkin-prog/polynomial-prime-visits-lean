module

public import PolynomialVisits.PrimePowerRoots
public import Mathlib.Basic.Real.Basic

/-! # The first estimate in (localfacts), uniform in all shifts -/

namespace PolynomialVisits
open Polynomial Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- At least one of the valuations is at least k. The representative is sampled
uniformly modulo q = p^k. -/
def familyRoots (P : ι → ℤ[X]) (s : ι → ℤ) (q : ℕ) :=
  univ.biUnion (fun i ↦ congruenceRoots (P i) (s i) q)

theorem mem_familyRoots {P : ι → ℤ[X]} {s : ι → ℤ} {q x : ℕ} :
    x ∈ familyRoots P s q ↔ x < q ∧ ∃ i, (q:ℤ) ∣ (P i).eval ((x:ℤ)+s i) := by
  simp [familyRoots,mem_congruenceRoots, exists_and_left]

theorem local_valuations {P : ι → ℤ[X]} (hP : ∀ i, (P i).natDegree ≠ 0)
    (hs : ∀ i, ((P i).map (Int.castRingHom ℚ)).Separable) :
    ∃ C : ℕ, ∀ {p k : ℕ}, p.Prime → 0 < k → ∀ s : ι → ℤ,
      (familyRoots P s (p^k)).card ≤ C ∧
      ((familyRoots P s (p^k)).card:ℝ) / ↑(p^k) ≤ C / (p:ℝ)^k := by
  choose c hc using fun i ↦ uniform_prime_power (hP i) (hs i)
  refine ⟨∑ i, c i, fun {p k} hp hk s ↦ ?_⟩
  have ha : (familyRoots P s (p^k)).card ≤ ∑ i, c i :=
    card_biUnion_le.trans (sum_le_sum fun i _ ↦ hc i hp hk (s i))
  refine ⟨ha, ?_⟩
  rw [Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ha) (pow_nonneg (Nat.cast_nonneg _) _)

end
end
end PolynomialVisits
