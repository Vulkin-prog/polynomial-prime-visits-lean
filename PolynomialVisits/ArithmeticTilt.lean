module

public import PolynomialVisits.TiltLoss
public import PolynomialVisits.DiscrepancySlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The arithmetic exponential weight on the same coupling and its cost on each shell -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {E : Finset ℕ} {v : ℕ → ι → ℕ}
  (G : Matched P s E W) (H : RootLimit P C) (hI : Inside L t m θ R δ)

def tiltValue (P : ι → ℤ[X]) (s : ι → ℤ) (W : Finset ℕ) (L t : ℝ)
    (m : ι → Bool) (θ : ι → ℝ) (n : ℕ) :=
  exp (potential L t m θ (listing P s W n) - cumulant P s L t m θ W)

def Matched.charged (G : Matched P s E W) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ)
    (z : ℕ × (W → ι → ℕ)) :=
  G.plan.law z * tiltValue P s W L t m θ z.1

theorem Matched.actual_marginal (G : Matched P s E W) (n : ℕ) :
    total G.plan.law Prod.fst n = uniform E n := by
  rw [total_as_prob,G.full.left_event (uniform_weight G.positive) (fun b ↦ b = n)]
  exact total_id _ _

theorem Matched.charged_marginal (G : Matched P s E W) (L t : ℝ) (m : ι → Bool)
    (θ : ι → ℝ) (n : ℕ) : total (G.charged L t m θ) Prod.fst n =
      uniform E n * tiltValue P s W L t m θ n := by
  exact (tilt_total G.plan.law Prod.fst (tiltValue P s W L t m θ) n).trans
    (by rw [G.actual_marginal])

theorem Matched.charged_weight (G : Matched P s E W) (L t : ℝ) (m : ι → Bool)
    (θ : ι → ℝ) : Weight (G.charged L t m θ) := by
  let g := tiltValue P s W L t m θ
  have hw : Weight (fun n ↦ uniform E n * g n) := by
    refine ⟨fun n ↦ mul_nonneg (uniform_nonneg E n) (exp_pos _).le,
      summable_of_ne_finset_zero (s := E) fun n hn ↦ ?_⟩
    simp [uniform,flag,hn]
  exact G.weight.lift_density (A := Prod.fst) (g := g) hw
    (fun _ ↦ (exp_pos _).le) fun n ↦ by rw [G.actual_marginal]

theorem Matched.charged_total (G : Matched P s E W) (L t : ℝ) (m : ι → Bool)
    (θ : ι → ℝ) : HasSum (G.charged L t m θ) (average E (tiltValue P s W L t m θ)) := by
  have hw := G.charged_weight L t m θ
  have he := (hw.partition Prod.fst).tsum_eq
  rw [←show ∑' z, G.charged L t m θ z = average E (tiltValue P s W L t m θ) from ?_]
  · exact hw.sum.hasSum
  rw [←he,tsum_eq_sum (s := E),average,sum_div]
  · exact sum_congr rfl fun n hn ↦ by
      rw [G.charged_marginal]
      simp [uniform,flag,hn,div_eq_mul_inv,mul_comm]
  exact fun n hn ↦ by simp [G.charged_marginal,uniform,flag,hn]

theorem potential_gap (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool)
    (θ : ι → ℝ) (z : ℕ × (W → ι → ℕ)) :
    |potential L t m θ (listing P s W z.1) - potential L t m θ z.2| ≤
      tiltRadius θ * discrepancy P s z := by
  have hn := gap_le P s L t m z
  rw [potential,potential,dotProduct,dotProduct,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [tiltRadius,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [←sub_mul,abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he := Nat.cast_le (α := ℝ) |>.mpr
    (single_le_sum (f := fun i ↦ (gap P s L t (score m) z i).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  refine le_trans ?_ (he.trans hn)
  rw [Nat.cast_natAbs,Int.cast_abs,gap,Pi.sub_apply,Int.cast_sub]
  exact le_rfl

theorem Matched.charge_bound (G : Matched P s E W) (L t : ℝ) (m : ι → Bool)
    (hθ : tiltRadius θ ≤ R) {z : ℕ × (W → ι → ℕ)} {x : ℝ}
    (hx : discrepancy P s z ≤ x) :
    G.charged L t m θ z ≤ exp (R*x) * G.bias L t m θ z := by
  rw [Matched.charged,Matched.bias,mul_left_comm,tiltValue,←exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (G.weight.pos _)
  have he := (abs_le.mp (potential_gap P s L t m θ z)).2
  have hh : 0 ≤ discrepancy P s z := distance_nonneg ..
  linarith only [he,mul_le_mul hθ hx hh ((radius_pos θ).trans hθ)]

end Valuations

end
end
end PolynomialVisits
