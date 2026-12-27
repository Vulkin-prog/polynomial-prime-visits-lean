module

public import PolynomialVisits.LongSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coupling against periodic weights without division by the density -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative
open scoped Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {S T W : Finset ℕ}
  {C L u₀ σ : ℝ} {d N K : ℕ} {f : ℕ → ℝ} {v : ℕ → ι → ℕ}

omit [Fintype ι] in
theorem weighted_sum (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ) (T : Finset ℕ)
    (f : ℕ → ℝ) (g : (T → ι → ℕ) → ℝ) :
    HasSum (fun a ↦ weighted P s N T f a * g a)
      (average (sample P s N) (fun z ↦ f z * g (listing P s T z))) := by
  have hh (z : ℕ) : HasSum (fun a ↦ f z * flag (listing P s T z = a) * g a)
      (f z * g (listing P s T z)) := by
    convert hasSum_ite_eq (listing P s T z) (f z * g (listing P s T z)) using 1
    funext a
    by_cases h : a = listing P s T z
    · subst a; simp [flag]
    simp [flag,h,Ne.symm h]
  have hs := (hasSum_sum (s := sample P s N) (f := fun z a ↦ f z *
    flag (listing P s T z = a) * g a) (fun z _ ↦ hh z)).div_const ((sample P s N).card:ℝ)
  simpa only [weighted,average,div_mul_eq_mul_div,sum_mul] using hs

theorem compare_weighted {μ ν g : (T → ι → ℕ) → ℝ} {a b q t δ X : ℝ}
    (hμ : HasSum μ a) (hm : ∀ i, 0 ≤ μ i) (hν : HasSum ν 1) (hn : ∀ i, 0 ≤ ν i)
    (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hg : ∀ i, |g i| ≤ 1)
    (hu : HasSum (fun i ↦ μ i * g i) b) (hv : HasSum (fun i ↦ ν i * g i) t)
    (ha : |a - q| ≤ 11 * δ * q) (ht : tailMass X ν ≤ δ)
    (he : ∀ i, (bill i:ℝ) ≤ X → |μ i - q * ν i| ≤ 11 * δ * (q * ν i)) :
    |b - q*t| ≤ 35 * δ * q := by
  have hi (i) : |μ i * g i - q * (ν i * g i)| ≤
      μ i - q * ν i + (22 * δ * q) * ν i + 2*q * (ν i * flag (X < (bill i:ℝ))) := by
    rw [←mul_assoc,←sub_mul,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hg i)).trans ?_
    have h₀ := mul_nonneg hq (hn i)
    by_cases h : X < (bill i:ℝ)
    · simp only [flag,ite_eq_left h,mul_one]
      rw [abs_le]
      constructor <;> linarith [hm i,mul_nonneg hδ h₀]
    simp only [flag,ite_eq_right h,mul_zero,add_zero]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (he i (le_of_not_gt h))).1,mul_nonneg hδ h₀]
  have h₁ := ((hμ.sub (hν.mul_left q)).add (hν.mul_left (22*δ*q))).add
    ((has_tail hν hn X).mul_left (2*q))
  have h₂ := hu.sub (hv.mul_left q)
  have he' := abs_le.mpr ⟨neg_le.mp (hasSum_le (fun i ↦ neg_le_abs _ |>.trans (hi i))
    h₂.neg h₁),hasSum_le (fun i ↦ le_abs_self _ |>.trans (hi i)) h₂ h₁⟩
  exact he'.trans (by linarith [(abs_le.mp ha).2,mul_le_mul_of_nonneg_left ht hq])

/-- Arbitrary tests of the list and an arbitrary nonnegative periodic weight.
The error is relative to the density of the weight, even when it vanishes. -/
theorem Scale.long_test (h : Scale P C σ L K)
    (hu : sieveThreshold C (σ/2000) ≤ u₀)
    (hl : u₀ ≤ L / log L)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (hf : Period d f) (hc : ∀ p ∈ T, Nat.Coprime d p) (s : ι → ℤ)
    (hs : exp (9*σ*L/10) * d ≤ ((sample P s N).card:ℝ))
    {g : (T → ι → ℕ) → ℝ} {a : ℝ} (hg : ∀ i, |g i| ≤ 1)
    (ha : HasSum (fun i ↦ distribution P s T i * g i) a) :
    |average (sample P s N) (fun z ↦ f z * g (listing P s T z)) - density d f * a| ≤
      35 * loss (σ/2000) u₀ * density d f := by
  have hw : HasSum (weighted P s N T f) (average (sample P s N) f) := by
    simpa only [mul_one] using weighted_sum P s N T f (fun _ ↦ 1)
  exact compare_weighted hw (fun i ↦ div_nonneg
    (sum_nonneg fun z _ ↦ mul_nonneg (hf.nonneg _) (flag_bounds _).1) (Nat.cast_nonneg _))
    (h.roots.model_law hp s) (distribution_nonneg hp P s) hf.density_nonneg
    (by unfold loss; positivity) hg (weighted_sum P s N T f g) ha (h.long_mass hu hl hf s hs)
    (h.roots.model_tail (h.regime hu hl) hp hb s)
    (h.long_weight hu hl hp hb hf hc s hs)

end Valuations

end
end
end PolynomialVisits
