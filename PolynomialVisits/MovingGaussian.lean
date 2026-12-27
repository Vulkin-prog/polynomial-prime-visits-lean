module

public import PolynomialVisits.MovingTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three limiting transition weights on the logarithmic mesh -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q T : ℕ} {x : Fin q → ℝ} {i j : Fin q} {u v : ℝ}
variable {κ : Type*} {A : Finset ℝ} {a : ℝ} {p r s : ℝ → κ → ℝ}
variable [Fintype κ] {m : κ → ℝ} {R : ℝ} {k k' : ℕ → κ → ℤ}
    {α : Type*} {f : Filter α} {n : α → ℕ} {l l' : α → ℕ → κ → ℤ}

def requirement (m : κ → ℝ) (k k' : ℕ → κ → ℤ) (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :=
  scaled m (logGap T (x i)) (request k k' x i T)

theorem manageable (hA : Powers A) (hx : x ∈ interior q)
    (hd : Function.Injective x) (hn : Tendsto n f atTop)
    (hk : ∀ᶠ z in f, Follows A m p R (l z) (n z))
    (hk' : ∀ᶠ z in f, Follows A m r R (l' z) (n z))
    (h : IsRecord x i ∨ 2*separation A p r*summit x i < x i) :
    Tendsto (fun z ↦ requirement m (l z) (l' z) x i (n z)) f
      (𝓝 (-(if IsRecord x i then p (1/2) else 0))) := by
  have he := (rounding_small hA hx i hn hk hk').sub
    (((along_limit hA p hx hd i).add (cross_small hA p r hx hd h)).comp hn)
  rw [add_zero,zero_sub] at he
  refine he.congr' ?_
  filter_upwards [hn.eventually (log_inside hx)] with z hz
  exact (scaled_request A m p r _ _ hz i).symm

theorem excessive (hA : Powers A) (hx : x ∈ interior q)
    (hd : Function.Injective x) (hn : Tendsto n f atTop)
    (hk : ∀ᶠ z in f, Follows A m p R (l z) (n z))
    (hk' : ∀ᶠ z in f, Follows A m r R (l' z) (n z))
    (hr : ¬ IsRecord x i) (hs : x i < 2*separation A p r*summit x i) :
    Tendsto (fun z ↦ relative A p r x i (n z) • requirement m (l z) (l' z) x i (n z)) f
      (𝓝 (-(p (separation A p r) - r (separation A p r)))) := by
  have he := (rounding_small hA hx i hn hk hk').sub ((along_limit hA p hx hd i).comp hn)
  have he' : Tendsto (fun z ↦ relative A p r x i (n z)) f (𝓝 0) :=
    (hard_switch hx hd hr hs).comp hn
  have hh := (he'.smul he).sub ((cross_large p r hx hd hr hs).comp hn)
  rw [zero_smul,zero_sub] at hh
  refine hh.congr' ?_
  filter_upwards [hn.eventually (log_inside hx)] with z hz
  simp only [Function.comp_apply,requirement,scaled_request A m p r _ _ hz i,
    ← smul_sub,sub_sub]

variable [DecidableEq κ] {V : Matrix κ κ ℝ}

def gate (V : Matrix κ κ ℝ) (A : Finset ℝ) (p r : ℝ → κ → ℝ)
    (x : Fin q → ℝ) (i : Fin q) :=
  if IsRecord x i then rho V (p (1/2))
  else if 2*separation A p r*summit x i < x i then (1:ℝ) else 0

theorem moving_gaussian (hv : V.PosDef) (hA : Powers A) (hx : x ∈ interior q)
    (hd : Function.Injective x) (hn : Tendsto n f atTop)
    (hk : ∀ᶠ z in f, Follows A m p R (l z) (n z))
    (hk' : ∀ᶠ z in f, Follows A m r R (l' z) (n z))
    (ht : ¬ IsRecord x i → x i ≠ 2*separation A p r*summit x i) :
    Tendsto (fun z ↦ gaussValue V (requirement m (l z) (l' z) x i (n z))) f
      (𝓝 (center V * gate V A p r x i)) := by
  by_cases he : IsRecord x i ∨ 2*separation A p r*summit x i < x i
  · have hh := (gaussValue_continuous V).continuousAt.tendsto.comp
      (manageable hA hx hd hn hk hk' he)
    rw [gaussValue_neg] at hh
    by_cases hr : IsRecord x i
    · simpa only [Function.comp_def,gate,ite_eq_left hr] using hh
    · simpa only [Function.comp_def,gate,ite_eq_right hr,ite_eq_left (he.resolve_left hr),rho_zero] using hh
  · push Not at he
    have hs := he.2.lt_of_ne (ht he.1)
    have hm := (separation_cases A p r).resolve_left (by
      intro hz; rw [hz,mul_zero,zero_mul] at hs; exact (mem_interior.mp hx i).1.not_gt hs)
    rw [gate,ite_eq_right he.1,ite_eq_right he.2.not_gt,mul_zero]
    exact gaussian_decay hv ((hard_switch hx hd he.1 hs).comp hn)
      (neg_ne_zero.mpr (sub_ne_zero.mpr hm.2)) (excessive hA hx hd hn hk hk' he.1 hs)

end Occupation

end
end
end PolynomialVisits
