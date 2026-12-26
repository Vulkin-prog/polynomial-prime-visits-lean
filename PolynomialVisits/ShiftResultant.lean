module

public import PolynomialVisits.ShiftGrowth
public import PolynomialVisits.PoissonChain
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exceptional primes divide a nonzero product of polynomial size -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι J : Type*} {P : ι → ℤ[X]} {s : ι → ℤ} {C L : ℝ} {F G : (ι → ℤ) → ℤ}
variable {i j : ι} {p : ℕ}

def translated (P : ι → ℤ[X]) (s : ι → ℤ) (i : ι) := taylor (s i) (P i)

def RelativelyPrime (P : ι → ℤ[X]) (s : ι → ℤ) :=
  Pairwise (fun i j ↦ IsCoprime ((translated P s i).map (Int.castRingHom ℚ))
    ((translated P s j).map (Int.castRingHom ℚ)))

theorem Controlled.det [DecidableEq J] [Fintype J] (M : (ι → ℤ) → Matrix J J ℤ)
    (h : ∀ i j, Controlled C (fun s ↦ M s i j)) :
    Controlled C (fun s ↦ (M s).det) := by
  simp_rw [Matrix.det_apply']
  exact Controlled.sum (f := fun σ s ↦ ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
    ∏ i, M s (σ i) i) _ fun σ ↦ (Controlled.const _ _).mul
      (Controlled.prod (f := fun i s ↦ M s (σ i) i) _ fun i ↦ h (σ i) i)

theorem Controlled.pair (m n : ℕ) {f g : (ι → ℤ) → ℤ[X]}
    (hf : ∀ k, Controlled C (fun s ↦ (f s).coeff k))
    (hg : ∀ k, Controlled C (fun s ↦ (g s).coeff k)) :
    Controlled C (fun s ↦ resultant (f s) (g s) m n) := by
  refine Controlled.det (fun s ↦ sylvester (f s) (g s) m n) ?_
  intro a b
  induction b using Fin.addCases with
  | left b =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    split_ifs
    · exact hg _
    exact Controlled.const _ _
  | right b =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    split_ifs
    · exact hf _
    exact Controlled.const _ _

theorem Controlled.result (hc : 0 ≤ C) (P : ι → ℤ[X]) (i j : ι) :
    Controlled C (fun s ↦ (translated P s i).resultant (translated P s j)) := by
  have he (k : ι) (n) : Controlled C (fun s ↦ (translated P s k).coeff n) := by
    simp_rw [translated,taylor_coeff]
    exact Controlled.eval hc k _
  have hx : (fun s ↦ (translated P s i).resultant (translated P s j)) =
      (fun s ↦ (translated P s i).resultant (translated P s j)
        (P i).natDegree (P j).natDegree) := by
    funext s
    unfold translated
    rw [natDegree_taylor,natDegree_taylor]
  rw [hx]
  exact Controlled.pair (f := fun s ↦ translated P s i) (g := fun s ↦ translated P s j)
    _ _ (he i) (he j)

variable [LinearOrder ι] [Fintype ι]

def resultProduct (P : ι → ℤ[X]) (s : ι → ℤ) :=
  ∏ i, ∏ j ∈ univ.filter (i < ·), (translated P s i).resultant (translated P s j)

theorem product_size (hc : 0 ≤ C) (P : ι → ℤ[X]) : Controlled C (resultProduct P) := by
  unfold resultProduct
  apply Controlled.prod (f := fun i s ↦
    ∏ j ∈ univ.filter (i < ·), (translated P s i).resultant (translated P s j))
  intro i
  exact Controlled.prod (f := fun j s ↦ (translated P s i).resultant (translated P s j))
    _ fun j ↦ Controlled.result hc P i j

theorem RelativelyPrime.nonzero (h : RelativelyPrime P s) :
    resultProduct P s ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦
    IdealSums.resultant_nonzero (h (mem_filter.mp hj).2.ne)

theorem divides_product (h : Family P) (hij : i < j) {z : ℕ}
    (hi : (p:ℤ) ∣ value P s z i) (hj : (p:ℤ) ∣ value P s z j) :
    (p:ℤ) ∣ resultProduct P s := by
  have hd : (p:ℤ) ∣ (translated P s i).resultant (translated P s j) := by
    refine IdealSums.common_root_resultant (x := (z:ℤ)) (Or.inl ?_) ?_ ?_
    · rw [translated,natDegree_taylor]; exact (h.degree i).ne'
    · rwa [translated,taylor_eval]
    rwa [translated,taylor_eval]
  unfold resultProduct
  refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_univ i))
  refine dvd_trans hd ?_
  exact dvd_prod_of_mem (fun j ↦ (translated P s i).resultant (translated P s j))
    (mem_filter.mpr ⟨mem_univ j,hij⟩)

theorem separated_of_not_dvd (h : Family P) (hp : ¬p ∣ (resultProduct P s).natAbs) :
    separated P s p := by
  intro z i j hi hj
  rw [←Int.natCast_dvd_natCast,Int.dvd_natAbs] at hp
  rcases lt_trichotomy i j with ht|ht|ht
  · exact (hp (divides_product h ht hi hj)).elim
  · exact ht
  exact (hp (divides_product h ht hj hi)).elim

end
end
end PolynomialVisits.Valuations
