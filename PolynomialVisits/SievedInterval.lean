module

public import PolynomialVisits.PeriodError
public import PolynomialVisits.SieveRelative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative moments on prime blocks from the Chinese remainder theorem -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {q d e N : ℕ} {f g : ℕ → ℝ} {S : Finset ℕ}
variable {ι : Type*} [Fintype ι] {B R : ι → Finset ℕ}
  {m : ι → ℕ} {x : ℕ → ℝ} {Y : ℕ → ℕ → ℝ} {δ : ℝ} {T : Finset ℕ}

structure System (T : Finset ℕ) (d : ℕ) (Y : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : Prop where
  primes : ∀ p ∈ T, p.Prime
  coprime : ∀ p ∈ T, Nat.Coprime d p
  test : ∀ p ∈ T, Period p (fun z ↦ Y z p)
  bounded : ∀ z, ∀ p ∈ T, Y z p ≤ 1
  local_mass : ∀ p ∈ T, density p (fun z ↦ Y z p) = x p
  half : ∀ p ∈ T, x p ≤ 1/2

theorem System.density_bounds (H : System T d Y x) {p : ℕ} (hp : p ∈ T) :
    x p ∈ Set.Icc (0:ℝ) (1/2) :=
  ⟨(H.local_mass p hp) ▸ (H.test p hp).density_nonneg,H.half p hp⟩

theorem System.restrict (H : System T d Y x) (h : S ⊆ T) : System S d Y x :=
  ⟨fun p hp ↦ H.primes p (h hp),fun p hp ↦ H.coprime p (h hp),
    fun p hp ↦ H.test p (h hp),fun z p hp ↦ H.bounded z p (h hp),
    fun p hp ↦ H.local_mass p (h hp),fun p hp ↦ H.half p (h hp)⟩

theorem System.intersections (H : System T d Y x) (hf : Period d f) :
    Period (d * ∏ p ∈ T, p) (fun z ↦ f z * ∏ p ∈ T, Y z p) ∧
    density (d * ∏ p ∈ T, p) (fun z ↦ f z * ∏ p ∈ T, Y z p) =
      density d f * ∏ p ∈ T, x p := by
  obtain ⟨h₁,h₂⟩ := Period.product (d := id) (u := fun p z ↦ Y z p) (S := T) H.test
    (fun p hp q hq h ↦ (Nat.coprime_primes (H.primes p hp) (H.primes q hq)).mpr h)
  refine ⟨hf.mul h₁,(hf.crt h₁ (Nat.coprime_prod_right_iff.mpr H.coprime)).trans ?_⟩
  exact congrArg (_ * ·) (h₂.trans (prod_congr rfl H.local_mass))

def weight (S : Finset ℕ) (f : ℕ → ℝ) (z : ℕ) := f z / S.card

theorem System.compare (H : System (univ.biUnion B) d Y x) (hf : Period d f)
    (hd : (Set.univ : Set ι).PairwiseDisjoint B) (hS : S ⊆ range N) (hs : 0 < S.card)
    (hb : ∀ R ∈ selections B, (∀ i, (R i).card ≤ 2*m i+1) →
      (((range N \ S).card:ℝ) + 1) * ↑(d * ∏ p ∈ univ.biUnion R, p) ≤ δ * S.card) :
    Compare S (weight S f) Y B m x (density d f) δ := by
  intro R hR hcard
  have hr : R ≤ B := mem_selections.mp hR
  have hsub : univ.biUnion R ⊆ univ.biUnion B := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i,hi,hr i hp⟩
  have hd' : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint R := by
    simpa using hd.mono hr
  obtain ⟨h₁,h₂⟩ := (H.restrict hsub).intersections hf
  have he := h₁.average_error hS hs (hb R hR hcard)
  rw [h₂,prod_biUnion hd'] at he
  simp_rw [average,prod_biUnion hd',sum_div] at he
  simpa only [moment,weight,monomial,div_mul_eq_mul_div,mul_assoc] using he

theorem System.sieve (H : System (univ.biUnion B) d Y x) (hf : Period d f)
    (hd : (Set.univ : Set ι).PairwiseDisjoint B) (hS : S ⊆ range N) (hs : 0 < S.card)
    (hδ : 0 ≤ δ)
    (hb : ∀ R ∈ selections B, (∀ i, (R i).card ≤ 2*m i+1) →
      (((range N \ S).card:ℝ) + 1) * ↑(d * ∏ p ∈ univ.biUnion R, p) ≤ δ * S.card)
    {t ε : ℝ} (ht : 0 < t) (he : ∑ i, blockTail B m x t i ≤ ε) (hu : ε ≤ 1/4) :
    |average S (fun z ↦ f z * avoid (univ.biUnion B) (Y z)) -
      density d f * avoid (univ.biUnion B) x| ≤
      (4 * ε + 3 * δ * exp (3 * densitySum B x)) *
        (density d f * avoid (univ.biUnion B) x) := by
  have hi (i) (p) (hp : p ∈ B i) : p ∈ univ.biUnion B :=
    mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  have ha := (H.compare hf hd hS hs hb).relative hf.density_nonneg hδ
    (fun z _ ↦ div_nonneg (hf.nonneg z) (Nat.cast_nonneg _))
    (fun z _ i p hp ↦ ⟨(H.test p (hi i p hp)).nonneg z,H.bounded z p (hi i p hp)⟩)
    (fun i p hp ↦ H.density_bounds (hi i p hp)) ht he hu
  simpa only [survivors,weight,survival_eq hd,div_mul_eq_mul_div,average,sum_div] using ha

end
end
end PolynomialVisits.Relative
