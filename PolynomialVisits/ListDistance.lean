module

public import PolynomialVisits.ActualMultiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # List discrepancy after agreement on a band of small primes -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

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

def distance (a b : W → ι → ℕ) := ∑ p : W, ∑ i, |(a p i:ℝ) - b p i|

def discrepancy (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ × (W → ι → ℕ)) :=
  distance (listing P s W z.1) z.2

def price (ι : Type*) [Fintype ι] (B : ℝ) := 1 + Fintype.card ι * (B+1)

theorem one_le_price (ι : Type*) [Fintype ι] (hb : 1 ≤ B) : 1 ≤ price ι B :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith))

theorem split_sum {M : Type*} [AddCommMonoid M] (h : T ⊆ W) (f : W → M) :
    ∑ p : W, f p = (∑ p : T, project h f p) + ∑ p : ↥(W \ T), project sdiff_subset f p := by
  let g (p : ℕ) := if hp : p ∈ W then f ⟨p,hp⟩ else 0
  have he (S : Finset ℕ) (hs : S ⊆ W) :
      ∑ p ∈ S, g p = ∑ p : S, project hs f p := by
    rw [sum_subtype S (p := (· ∈ S)) (fun _ ↦ Iff.rfl)]
    exact sum_congr rfl fun p _ ↦ by simp [project,g,hs p.2]
  rw [add_comm,←he _ h,←he _ sdiff_subset,sum_sdiff h,he W Subset.rfl]
  rfl

theorem distance_nonneg (a b : W → ι → ℕ) : 0 ≤ distance a b :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

theorem distance_le_volume (a b : W → ι → ℕ) :
    distance a b ≤ volume a + volume b := by
  rw [volume,volume,←sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ ↦ abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (b p i)],
    by linarith [Nat.cast_nonneg (α := ℝ) (a p i)]⟩

theorem off_band (h : T ⊆ W) (z : ℕ × (W → ι → ℕ)) (he : ¬disagree P s h z) :
    discrepancy P s z =
      distance (listing P s (W \ T) z.1) (project sdiff_subset z.2) := by
  rw [discrepancy,distance,split_sum h]
  have hz : (∑ p : T, project h
      (fun p ↦ ∑ i, |(listing P s W z.1 p i:ℝ) - z.2 p i|) p) = 0 := by
    apply sum_eq_zero
    intro p _
    dsimp only [project]
    rw [agree_low h z he ⟨p,h p.2⟩ p.2]
    simp
  rw [hz,zero_add]
  rfl

theorem BoundedValues.distance_bound (H : BoundedValues P s E L B)
    (h : band L M u₀ ⊆ observed L M B) (hl : 0 < L) (hu : 0 < u₀)
    (z : ℕ × (observed L M B → ι → ℕ)) (hz : z.1 ∈ E)
    (he : ¬disagree P s h z)
    (ht : height (project (show above L M B u₀ ⊆ observed L M B from sdiff_subset) z.2) ≤ u₀) :
    discrepancy P s z < price ι B * u₀ := by
  have ha := H.volume_le (T := above L M B u₀) hl hu
    (fun _ hp ↦ (mem_above hp).1) (fun _ hp ↦
      (le_log_iff_exp_le (Nat.cast_pos.mpr (mem_above hp).1.pos)).mpr
        (mem_above hp).2.1.le) hz
  have hg := (volume_le_height (project (show above L M B u₀ ⊆ observed L M B from sdiff_subset) z.2)).trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  rw [off_band h z he]
  exact lt_of_le_of_lt ((distance_le_volume _ _).trans (add_le_add ha hg)) (by
    unfold price; linarith)

end
end
end PolynomialVisits.Valuations
