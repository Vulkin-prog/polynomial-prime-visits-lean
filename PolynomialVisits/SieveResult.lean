module

public import PolynomialVisits.SieveTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An effective relative fundamental lemma for periodic weights on an interval -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {N n r d : ℕ} {S T : Finset ℕ} {H C L c u σ : ℝ} {x : ℕ → ℝ}
  {B R : Fin n → Finset ℕ}
variable {f : ℕ → ℝ} {Y : ℕ → ℕ → ℝ}

theorem Regime.density_sum (h : Regime C c L u) (hp : ∀ p ∈ T, p.Prime)
    (hx : ∀ p ∈ T, x p ≤ C * (p:ℝ)⁻¹) (hT : ∀ p ∈ T, log p ≤ L/u) :
    3 * (∑ p ∈ T, x p) ≤ 500 * c * L := by
  have hv := h.pos
  have hL := h.length
  have he (p : ℕ) (h : p ∈ T) : 1/3 ≤ log p := by
    have hu := add_one_le_exp (-(log 2))
    rw [exp_neg,exp_log (by norm_num)] at hu
    linarith [log_le_log (zero_lt_two (α := ℝ)) (by exact_mod_cast (hp p h).two_le :
      (2:ℝ) ≤ p)]
  have hs := total_density (by norm_num : (0:ℝ) < 1/3) (by positivity : 0 ≤ L/u)
    hp (fun p h ↦ ⟨he p h,hT p h⟩) h.constant hx
  have ht := mul_le_mul_of_nonneg_right h.total hL.le
  apply le_of_mul_le_mul_right _ hv
  field_simp at hs
  linarith only [hs,ht]

theorem Regime.interval (h : Regime C c L u) (hf : Period d f)
    (ha : System T d Y x) (hx : ∀ p ∈ T, x p ≤ C * (p:ℝ)⁻¹)
    (hT : ∀ p ∈ T, log p ≤ L/u) (hS : S ⊆ Finset.range N) (hs : 0 < S.card)
    (hsize : (((Finset.range N \ S).card:ℝ) + 1) * d ≤ exp (-(1005*c*L)) * S.card) :
    |average S (fun z ↦ f z * avoid T (Y z)) - density d f * avoid T x| ≤
      11 * loss c u * (density d f * avoid T x) := by
  obtain ⟨n,B,hu,hd,hb⟩ := bands_exist ha.primes hT
  let δ := exp (-(1000*c*L))
  have hv := h.pos
  have hL := h.length
  have hH := div_pos hL hv
  have hp : ∀ p ∈ univ.biUnion B, p.Prime := by rw [hu]; exact ha.primes
  have hh : System (univ.biUnion B) d Y x := by rwa [hu]
  have hi (i) (p) (hp : p ∈ B i) : p ∈ T := by
    rw [← hu]
    exact mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  have herr := h.tail (B := B) (x := x) (fun i ↦
    (hb i).density hH (fun p hp ↦ ha.primes p (hi _ _ hp))
      h.constant (fun p hp ↦ hx p (hi _ _ hp)))
  have hb' (R : Fin n → Finset ℕ) (hr : R ∈ selections B)
      (hc : ∀ i, (R i).card ≤ 2*orderAt (initial c u) i+1) :
      (((Finset.range N \ S).card:ℝ)+1) * ↑(d * ∏ p ∈ univ.biUnion R, p) ≤ δ * S.card := by
    have he := (product_budget hb hd hH.le hp hr hc).trans
      (exp_le_exp.mpr (order_budget h.pos hL.le h.room))
    rw [Nat.cast_mul,←mul_assoc]
    refine le_trans (mul_le_mul hsize he (by positivity) (by positivity)) ?_
    rw [mul_right_comm,←exp_add,show -(1005*c*L)+5*c*L = -(1000*c*L) by ring]
  have hw := hh.sieve hf hd hS hs (show 0 ≤ δ from (exp_pos _).le) hb'
    (by linarith : 0 < 2+u) herr h.small
  rw [hu] at hw
  have hd' : densitySum B x = ∑ p ∈ T, x p := by
    conv_rhs => rw [←hu,sum_biUnion (by simpa using hd)]
    rfl
  have hδ : δ * exp (3*densitySum B x) ≤ loss c u := by
    rw [hd']
    unfold δ loss
    rw [←exp_add,exp_le_exp]
    have hc := h.rate
    linarith only [h.density_sum ha.primes hx hT,mul_le_mul_of_nonneg_left h.range hc.le,
      mul_pos hc hL]
  refine hw.trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg hf.density_nonneg (avoid_pos (fun _ hp ↦ ha.density_bounds hp)).le))
  linarith only [hδ]

end
end
end PolynomialVisits.Relative
