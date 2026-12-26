module

public import PolynomialVisits.ProductLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gluing the matched arithmetic law to independent Poisson sites -/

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

abbrev ListSpace (ι : Type*) (W : Finset ℕ) := W → ι → ℕ
abbrev PairSpace (ι : Type*) (W : Finset ℕ) := ListSpace ι W × ListSpace ι W
abbrev Space (ι : Type*) (W : Finset ℕ) := (ℕ × ListSpace ι W) × PairSpace ι W

structure WithCounts (R : Matched P s E W) where
  sites : ∀ p : W, Link P s p
  joint : Allocation R.plan.law (combined sites).law
  full : joint.Complete
  agrees : joint.Same Prod.snd Prod.fst

variable {R : Matched P s E W}

theorem Matched.with_counts (R : Matched P s E W) (H : RootLimit P C) :
    Nonempty (WithCounts R) := by
  let L : ∀ p : W, Link P s p := fun p ↦ Classical.choice (H.link (R.prime _ p.2) s)
  obtain ⟨T,ht,he⟩ := glue R.full (combined_full L) (uniform_weight R.positive)
    (H.weight R.prime s)
  exact ⟨L,T,ht,he⟩

namespace WithCounts
variable (G : WithCounts R)

def law : Space ι W → ℝ := G.joint.law

theorem weight : Weight G.law := G.joint.weight R.weight

theorem law_sum : HasSum G.law 1 := by
  have he := G.full.sum R.weight
  rwa [R.law_sum.tsum_eq] at he

theorem first_event (H : ℕ × ListSpace ι W → Prop) :
    prob G.law (fun z ↦ H z.1) = prob R.plan.law H :=
  G.full.left_event R.weight H

theorem second_event (H : PairSpace ι W → Prop) :
    prob G.law (fun z ↦ H z.2) = prob (combined G.sites).law H :=
  G.full.right_event R.weight H

theorem array_event (h : RootLimit P C) (H : ListSpace ι W → Prop) :
    prob G.law (fun z ↦ H z.2.2) = prob (poissonArray P W) H :=
  (G.second_event (fun z ↦ H z.2)).trans
    ((combined_full G.sites).right_event (h.weight R.prime s) H)

theorem left_mass (a : ℕ × ListSpace ι W) : total G.law Prod.fst a = R.plan.law a :=
  G.full.first R.weight a

theorem support (z : Space ι W) (hz : G.law z ≠ 0) : z.1.2 = z.2.1 :=
  of_not_not fun h ↦ hz (G.agrees z.1 z.2 h)

theorem site_defect (H : RootLimit P C) (q : W) :
    prob G.law (fun z ↦ rare (z.2.1 q,z.2.2 q)) =
      prob (G.sites q).plan.law rare :=
  (G.second_event (fun z ↦ rare (z.1 q,z.2 q))).trans
    (site_event H R.prime G.sites q rare)

def issue (T : Finset ℕ) (z : Space ι W) :=
  ∃ q : W, q.val ∈ T ∧ rare (z.2.1 q,z.2.2 q)

theorem issues (H : RootLimit P C) (h : T ⊆ W) (F : ℕ → ℝ)
    (hf : ∀ q : W, q.val ∈ T → prob (G.sites q).plan.law rare ≤ F q) :
    prob G.law (issue T) ≤ ∑ p ∈ T, F p := by
  let e (p : T) : W := ⟨p,h p.2⟩
  let fl (p : T) (z : Space ι W) := rare (z.2.1 (e p),z.2.2 (e p))
  rw [sum_subtype T (p := (· ∈ T)) (fun _ ↦ Iff.rfl)]
  refine (G.weight.mono ?_).trans ((G.weight.finite_union univ fl).trans ?_)
  · rintro z ⟨q,hq,hr⟩
    exact ⟨⟨q,hq⟩,mem_univ _,hr⟩
  exact sum_le_sum fun p _ ↦ (G.site_defect H (e p)).trans_le (hf (e p) p.2)

end WithCounts

end
end
end PolynomialVisits.Valuations
