module

public import PolynomialVisits.CoordinateMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar counts on sublists of the common matching -/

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
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {R : Matched P s E W} {m : ι → Bool} {Y : ℕ → ℝ}

theorem matched_image (R : Matched P s E W) (x : ℕ) :
    prob R.plan.law (fun z ↦ z.1 = x) = uniform E x :=
  (R.full.left_event (uniform_weight R.positive) (fun y ↦ y = x)).trans (point_prob ..)

theorem matched_project (R : Matched P s E W) (H : RootLimit P C) (h : T ⊆ W)
    (a : T → ι → ℕ) :
    prob R.plan.law (fun z ↦ project h z.2 = a) = distribution P s T a := by
  rw [R.full.right_event (uniform_weight R.positive) (fun b ↦ project h b = a),
    H.sub_event R.prime h s (fun b ↦ b = a),point_prob]

theorem sub_distance (h : T ⊆ W) (a b : W → ι → ℕ) : distance (project h a) (project h b) ≤
    distance a b := by
  let w (p : ℕ) := if hp : p ∈ W then ∑ i, |(a ⟨p,hp⟩ i:ℝ) - b ⟨p,hp⟩ i| else 0
  have hw (p : ℕ) : 0 ≤ w p := by unfold w; split <;> positivity
  have he := sum_le_sum_of_subset_of_nonneg h (f := w) fun p _ _ ↦ hw p
  rw [←sum_attach T w,←sum_attach W w] at he
  refine le_trans ?_ (he.trans ?_)
  · exact (sum_congr rfl fun p _ ↦ by simp only [w,dite_eq_left (h p.2),project]).le
  · exact (sum_congr rfl fun p _ ↦ by simp only [w,dite_eq_left p.2]).le

theorem hits_distance (m : Bool) (i : ι) (a b : T → ι → ℕ) :
    |hits i m a - hits i m b| ≤ distance a b := by
  rw [hits,hits,←sum_sub_distrib,distance]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦
    (count_lipschitz m (a p i) (b p i)).trans
      (single_le_sum (f := fun j ↦ |(a p j:ℝ) - b p j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)))

omit [Fintype ι] in
theorem vector_hits (P : ι → ℤ[X]) (s : ι → ℤ) (L B t : ℝ) (m : ι → Bool) (x : ℕ) (i : ι) :
    (vector P s L B t m x i:ℝ) = hits i (m i) (listing P s (observed L t B) x) := by
  rw [vector,Finset.sum_apply,Int.cast_sum,hits]
  simp only [score,Int.cast_natCast,listing]
  exact (sum_attach (observed L t B) (fun p ↦ (count (m i) (order P s x p i):ℝ))).symm

omit [Fintype ι] in
theorem intensity_eq (P : ι → ℤ[X]) (L B t : ℝ) (i : ι) :
    intensity P (observed L t B) i = (modelRate (P i) (exp L) B t:ℝ) := by
  rw [intensity,modelRate,←Real.exp_mul,NNReal.coe_sum]
  exact sum_attach (observed L t B) (fun p ↦ (primeRate (P i) p:ℝ))

theorem matched_average (R : Matched P s E W) (f : ℕ → ℝ)
    {g : ℕ × ListSpace ι W → ℝ} (hg : Moment R.plan.law g C)
    (hg₀ : ∀ z, 0 ≤ g z) (he : ∀ z, f z.1 ≤ g z) :
    average E f ≤ C := by
  let f' (x : ℕ) := max (f x) 0
  have hh (x : ℕ) : 0 ≤ f' x := le_max_right ..
  have hw := hg.mono R.weight (G := fun z ↦ f' z.1) (fun _ ↦ hh _)
    (fun z ↦ max_le (he z) (hg₀ z))
  have hs : Moment (uniform E) f' C := Moment.push Prod.fst hw (matched_image R)
  rw [average,sum_div]
  refine (sum_le_sum fun x hx ↦ ?_).trans (hs.finite (uniform_weight R.positive) hh E)
  rw [uniform,flag,ite_eq_left hx,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)

theorem matched_scalar (R : Matched P s E W) (H : RootLimit P C) (h : T ⊆ W)
    (i : ι) (m : Bool) (ht : |θ| ≤ 1/4) :
    Moment R.plan.law (fun z ↦ exp (θ * (hits i m (project h z.2) - intensity P T i)))
      (exp (θ^2 * intensity P T i + 32*C*|θ|)) :=
  (H.hit_centered (fun _ hp ↦ R.prime _ (h hp)) s i m ht).pull R.weight
    (fun _ ↦ (exp_pos _).le) (fun z ↦ project h z.2) (matched_project R H h)

theorem matched_deviation (h : T ⊆ W) (P : ι → ℤ[X]) (s : ι → ℤ)
    (i : ι) (m : Bool) (z : ℕ × ListSpace ι W) :
    |hits i m (listing P s T z.1) - hits i m (project h z.2)| ≤ discrepancy P s z :=
  (hits_distance m i _ _).trans (sub_distance h (listing P s W z.1) z.2)

theorem matched_linear (R : Matched P s E W) (H : RootLimit P C) (h : T ⊆ W)
    (i : ι) (m : Bool) (ht : |θ| ≤ 1/4) {D₀ : ℝ} (hd : Moment R.plan.law (discrepancy P s) D₀) :
    1 + θ * (average E (fun x ↦ hits i m (listing P s T x)) - intensity P T i) ≤
      exp (θ^2 * intensity P T i + 32*C*|θ|) + |θ| * D₀ := by
  have hn := (Nat.cast_pos.mpr R.positive : 0 < (E.card:ℝ))
  have he : 1 + θ * (average E (fun x ↦ hits i m (listing P s T x)) - intensity P T i) =
      average E (fun x ↦ 1 + θ*(hits i m (listing P s T x) - intensity P T i)) := by
    rw [average,average,sum_add_distrib,←mul_sum,sum_sub_distrib,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    field_simp
  rw [he]
  refine matched_average R _ ((matched_scalar R H h i m ht).add (hd.scale (abs_nonneg θ)))
    (fun z ↦ add_nonneg (exp_pos _).le (mul_nonneg (abs_nonneg _) (distance_nonneg ..)))
    (fun z ↦ ?_)
  have hu := mul_le_mul_of_nonneg_left (matched_deviation h P s i m z) (abs_nonneg θ)
  rw [←abs_mul] at hu
  linarith [(abs_le.mp hu).2,add_one_le_exp (θ*(hits i m (project h z.2)-intensity P T i))]

end
end
end PolynomialVisits.Valuations
