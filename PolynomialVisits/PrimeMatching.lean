module

public import PolynomialVisits.SampleLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single coupling saturating every initial segment of the primes -/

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

def initial (T W : Finset ℕ) := ∀ p ∈ T, ∀ q ∈ W, q ≤ p → q ∈ T
def through (W : Finset ℕ) (n : ℕ) := W.filter (· ≤ n)

theorem through_le (W : Finset ℕ) (n : ℕ) : through W n ⊆ W := filter_subset _ _

theorem initial_through (h : T ⊆ W) (ht : initial T W) (hp₀ : ∀ p ∈ W, 0 < p) : through W (T.sup id) = T := by
  ext q
  rw [through,mem_filter]
  refine ⟨fun hq ↦ ?_,fun hq ↦ ⟨h hq,le_sup (f := id) hq⟩⟩
  rcases T.eq_empty_or_nonempty with he|he
  · have hq₀ : q ≤ 0 := by simpa [he] using hq.2
    exact False.elim ((hp₀ q hq.1).not_ge hq₀)
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup T he id
  exact ht p hp q hq.1 (hq.2.trans_eq he)

omit [Fintype ι] in
theorem nested_through (P : ι → ℤ[X]) (s : ι → ℤ) (W : Finset ℕ) :
    Nested (κ := fun n ↦ through W n → ι → ℕ)
      (fun n ↦ listing P s (through W n))
      (fun n ↦ project (α := ι → ℕ) (through_le W n)) := by
  intro i j hij z a h
  funext p
  obtain ⟨hp,hq⟩ := mem_filter.mp p.2
  exact congrFun h ⟨p,mem_filter.mpr ⟨hp,hq.trans hij⟩⟩

structure Matched (P : ι → ℤ[X]) (s : ι → ℤ) (E W : Finset ℕ) where
  plan : Allocation (uniform E) (distribution P s W)
  positive : 0 < E.card
  prime : ∀ p ∈ W, p.Prime
  full : plan.Complete
  saturates : ∀ T (h : T ⊆ W), initial T W →
    plan.Saturated (listing P s T) (project h)

theorem RootLimit.match_primes (h : RootLimit P C) (hp : ∀ p ∈ W, p.Prime)
    (he : 0 < E.card) (s : ι → ℤ) : Nonempty (Matched P s E W) := by
  have ha := uniform_weight he
  have hb := h.weight hp s
  have hg := (uniform_sum he).tsum_eq.trans (h.model_law hp s).tsum_eq.symm
  obtain ⟨R,hr,hs⟩ := (nested_through P s W).matching ha hb hg (range (W.sup id + 1))
  refine ⟨R,he,hp,hr,?_⟩
  intro T ht hx
  have hh : T.sup id ∈ range (W.sup id + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (sup_mono ht))
  have hq : ∀ U, U = T → ∀ e : U ⊆ W, R.Saturated (listing P s U) (project e) →
      R.Saturated (listing P s T) (project ht) := by
    intro U he' e hu
    subst U
    exact hu
  exact hq _ (initial_through ht hx (fun _ hm ↦ (hp _ hm).pos)) _ (hs _ hh)

theorem band_initial (L M B u₀ : ℝ) : initial (band L M u₀) (observed L M B) := by
  intro p hp q hq h
  exact mem_band.mpr ⟨(mem_observed.mp hq).1,(mem_observed.mp hq).2.1,
    (Nat.cast_le.mpr h).trans (mem_band.mp hp).2.2⟩

end
end
end PolynomialVisits.Valuations
