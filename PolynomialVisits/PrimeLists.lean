module

public import PolynomialVisits.AdditionalDivisor
public import PolynomialVisits.ExponentialTailSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two probability laws on complete lists of valuations -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}

def extend {ι : Type*} {T : Finset ℕ} (a : T → ι → ℕ) (p : ℕ) :=
  if h : p ∈ T then a ⟨p,h⟩ else 0

def listing {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (T : Finset ℕ)
    (z : ℕ) (p : T) := order P s z p

def bill {T : Finset ℕ} (a : T → ι → ℕ) := ∏ p : T, p.val ^ high (a p)

def distribution (P : ι → ℤ[X]) (s : ι → ℤ) (T : Finset ℕ) (a : T → ι → ℕ) :=
  ∏ p : T, exactMass P s p (a p)

def countsLaw {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ)
    (T : Finset ℕ) (a : T → ι → ℕ) :=
  average (sample P s N) (fun z ↦ flag (listing P s T z = a))

theorem cost_extend (a : T → ι → ℕ) : cost T (extend a) = bill a := by
  rw [cost,prod_subtype T (p := (· ∈ T)) (fun _ ↦ Iff.rfl),bill]
  exact prod_congr rfl fun p _ ↦ by simp [extend,p.property]

theorem model_extend (P : ι → ℤ[X]) (s : ι → ℤ) (a : T → ι → ℕ) :
    model P s T (extend a) = distribution P s T a := by
  rw [model,prod_subtype T (p := (· ∈ T)) (fun _ ↦ Iff.rfl),distribution]
  exact prod_congr rfl fun p _ ↦ by simp [extend,p.property]

theorem bill_pos (hp : ∀ p ∈ T, p.Prime) (a : T → ι → ℕ) :
    0 < bill a := prod_pos fun p _ ↦ pow_pos (hp _ p.2).pos _

theorem distribution_nonneg (hp : ∀ p ∈ T, p.Prime)
    (P : ι → ℤ[X]) (s : ι → ℤ) (a : T → ι → ℕ) :
    0 ≤ distribution P s T a := prod_nonneg fun p _ ↦ exact_nonneg (hp _ p.2) P s _

theorem RootLimit.model_law (H : RootLimit P C) (hp : ∀ p ∈ T, p.Prime) (s : ι → ℤ) :
    HasSum (distribution P s T) 1 := by
  have he := pi_mass (ι := T)
    (fun p ↦ exact_nonneg (hp p p.2) P s) (fun p ↦ H.exact_law (hp p p.2) s)
  unfold distribution
  simpa only [prod_const_one] using he

omit [Fintype ι] in
theorem counts_nonneg (a : T → ι → ℕ) (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ) :
    0 ≤ countsLaw P s N T a :=
  div_nonneg (sum_nonneg fun _ _ ↦ (flag_bounds _).1) (Nat.cast_nonneg _)

omit [Fintype ι] in
theorem empirical_law {α β : Type*} {S : Finset α} (g : α → β) (hh : 0 < S.card) :
    HasSum (fun a ↦ average S (fun z ↦ flag (g z = a))) 1 := by
  have he (z) : HasSum (fun a ↦ flag (g z = a)) 1 := by
    simpa [flag,eq_comm] using hasSum_ite_eq (g z) (1:ℝ)
  have ht := (hasSum_sum (s := S) (f := fun z a ↦ flag (g z = a))
    (fun z _ ↦ he z)).div_const (S.card:ℝ)
  simpa only [average,sum_const,nsmul_eq_mul,mul_one,div_self (show (S.card:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hh.ne')]
    using ht

omit [Fintype ι] in
theorem actual_law (hs : 0 < (sample P s N).card) (T : Finset ℕ) :
    HasSum (countsLaw P s N T) 1 := empirical_law (listing P s T) hs

omit [Fintype ι] in
theorem counts_eq (hp : ∀ p ∈ T, p.Prime) (a : T → ι → ℕ) :
    countsLaw P s N T a = average (sample P s N) (prescribe P s T (extend a)) := by
  unfold countsLaw average
  congr 1
  refine sum_congr rfl fun z hz ↦ ?_
  rw [prescribe_iff hp (mem_filter.mp hz).2]
  apply congrArg flag
  unfold listing
  rw [funext_iff]
  exact propext ⟨fun h p hp ↦ by simpa [extend,hp] using h ⟨p,hp⟩,
    fun h p ↦ by simpa [extend,p.2] using h p p.2⟩

theorem Scale.relative_cell (h : Scale P C σ L K) (hn : exp (σ*L) ≤ (N:ℝ))
    (hu : sieveThreshold C (σ/2000) ≤ u₀)
    (hl : u₀ ≤ L / log L)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, log p ≤ L/u₀)
    (a : T → ι → ℕ) (ha : (bill a:ℝ) ≤ exp (σ*L/50)) (s : ι → ℤ) :
    |countsLaw P s N T a - distribution P s T a| ≤
      11 * loss (σ/2000) u₀ * distribution P s T a := by
  rw [counts_eq hp,←model_extend]
  exact h.cell hn hu hl hp hb (by rwa [cost_extend]) s

end
end
end PolynomialVisits.Valuations
