module

public import PolynomialVisits.Conditioning
public import PolynomialVisits.MatchedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Product law on an arbitrary sublist and independence of the complement -/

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

def project {α : Type*} (h : T ⊆ W) (f : W → α) (p : T) : α := f ⟨p,h p.2⟩

def splitList {α : Type*} (h : T ⊆ W) :
    (W → α) ≃ (T → α) × (↥(W \ T) → α) where
  toFun f := (project h f,project sdiff_subset f)
  invFun z p := if ht : p.val ∈ T then z.1 ⟨p,ht⟩ else z.2 ⟨p,mem_sdiff.mpr ⟨p.2,ht⟩⟩
  left_inv f := by funext p; simp [project]
  right_inv z := by
    refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
    · simp [project,p.2]
    · simp [project,(mem_sdiff.mp p.2).2]

theorem split_prod {M : Type*} [CommMonoid M] (h : T ⊆ W) (f : W → M) :
    ∏ p : W, f p = (∏ p : T, project h f p) * ∏ p : ↥(W \ T), project sdiff_subset f p := by
  let g (p : ℕ) := if hp : p ∈ W then f ⟨p,hp⟩ else 1
  have he (S : Finset ℕ) (hs : S ⊆ W) :
      ∏ p ∈ S, g p = ∏ p : S, project hs f p := by
    rw [prod_subtype S (p := (· ∈ S)) (fun _ ↦ Iff.rfl)]
    exact prod_congr rfl fun p _ ↦ by simp [project,g,hs p.2]
  rw [mul_comm,←he _ h,←he _ sdiff_subset,prod_sdiff h,he W Subset.rfl]
  rfl

theorem distribution_split (h : T ⊆ W) (P : ι → ℤ[X]) (s : ι → ℤ)
    (a : W → ι → ℕ) :
    distribution P s W a = distribution P s T (project h a) *
      distribution P s (W \ T) (project sdiff_subset a) :=
  split_prod h (fun p ↦ exactMass P s p (a p))

theorem RootLimit.weight (H : RootLimit P C) (hp : ∀ p ∈ W, p.Prime) (s : ι → ℤ) :
    Weight (distribution P s W) :=
  Weight.of_sum (distribution_nonneg hp P s) (H.model_law hp s)

theorem RootLimit.project_list (H : RootLimit P C) (hp : ∀ p ∈ W, p.Prime)
    (h : T ⊆ W) (s : ι → ℤ) (a : T → ι → ℕ) :
    total (distribution P s W) (project h) a = distribution P s T a := by
  let e := splitList (α := ι → ℕ) h
  let f := Matching.block (distribution P s W) (project h) a
  have hf := ((H.weight hp s).cut (project h) a).sum
  have he (z) : distribution P s W (e.symm z) =
      distribution P s T z.1 * distribution P s (W \ T) z.2 := by
    rw [distribution_split h]
    change distribution P s T (e (e.symm z)).1 * distribution P s (W \ T) (e (e.symm z)).2 = _
    rw [e.apply_symm_apply]
  have hg (z) : f (e.symm z) =
      (if z.1 = a then distribution P s T a * distribution P s (W \ T) z.2 else 0) := by
    have hh : project h (e.symm z) = z.1 := congrArg Prod.fst (e.apply_symm_apply z)
    simp only [f,Matching.block,hh,he]
    split
    · rename_i h; rw [h]
    rfl
  have hsum : Summable (fun z ↦ f (e.symm z)) := e.symm.summable_iff.mpr hf
  rw [total,←e.symm.tsum_eq f,hsum.tsum_prod,tsum_eq_single a]
  have ht := H.model_law (T := W \ T) (fun p hh ↦ hp p (mem_sdiff.mp hh).1) s
  · simp [hg,tsum_mul_left,ht.tsum_eq]
  intro b hb
  simp [hg,hb]

end
end
end PolynomialVisits.Valuations
