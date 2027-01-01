module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Finiteness
public import PolynomialVisits

/-! # Proofs of local laws and visit limits

The definitions and the formal statements agree with the separate comparison file.
Every substantive proof is obtained from the independently compiled proof library.
-/
open Finset Real Filter Polynomial MeasureTheory ProbabilityTheory UniqueFactorizationMonoid
open scoped Classical Topology NNReal ENNReal
@[expose] public section
noncomputable section
namespace Visits
universe u v w z
/-! ## Arithmetic parameters, probability masses and projected counts -/
section
variable {ι κ : Type*}
variable {X Y E : Type*} [NormedAddCommGroup E]
/-- Poisson mass at x. -/ def mass (t : ℝ) (x : ℕ) : ℝ := exp (-t) * t ^ x / x.factorial
/-- Take nonnegative parts. -/ def countsOf (x : ι → ℤ) := fun a ↦ (x a).toNat
/-- Zero off the positive orthant. -/ def extendCounts {A : Type*} [Zero A] (f : (ι → ℕ) → A) (x : ι → ℤ) : A := by
  classical
  exact if ∀ a, 0 ≤ x a then f (countsOf x) else 0
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- Product Poisson mass. -/ def poissonWeight (r : ι → ℝ≥0) (x : ι → ℕ) : ℝ := ∏ a, mass (r a) (x a)
/-- Product Poisson law on the lattice. -/ def qMass (t : ι → ℝ≥0) : (ι → ℤ) → ℝ := extendCounts (poissonWeight t)
/-- Complex-valued mass. -/ def qC (t : ι → ℝ≥0) (x : ι → ℤ) := (qMass t x : ℂ)
/-- Backward difference. -/ def delta (a : ι) (g : (ι → ℤ) → ℂ) (x : ι → ℤ) := g (x - Pi.single a 1) - g x
/-- Euclidean length. -/ def radius (w : ι → ℤ) := √(∑ a, (w a : ℝ)^2)
/-- Relative entropy. -/ def KL (p q : X → ℝ) := ∑' x, p x * log (p x / q x)
/-- Total variation distance. -/ def TV (p q : X → ℝ) := (∑' x, |p x - q x|) / 2
/-- Summability of the entropy series. -/ def FiniteKL (p q : X → ℝ) := Summable (fun x ↦ p x * log (p x / q x))
/-- Sum over the fibre. -/ def pushMass (φ : X → Y) (f : X → E) (y : Y) : E := ∑' x : φ ⁻¹' {y}, f x
/-- Squared ℓ¹ and weighted ℓ² costs. -/ def lawCost (W : ℝ) (g : Y → ℂ) : ℝ := (∑' y, ‖g y‖)^2 + W * ∑' y, ‖g y‖^2
/-- Coordinate vector. -/ def stepAt (i : ι) : ι → ℤ := Pi.single i 1
/-- Poisson Stein difference. -/
def stein (i : ι) (s : ℝ) (g : (ι → ℤ) → ℂ) (x : ι → ℤ) := (((x i : ℝ) + 1) / s : ℝ) * g (x + stepAt i) - g x
/-- Reciprocal size of a typical atom. -/ def atomScale (d j : ℕ) := (√(j:ℝ))^d
/-- Real extension. -/ def realImage (φ : (ι → ℤ) →+ (κ → ℤ)) (u : ι → ℝ) (b : κ) := ∑ i, u i * (φ (stepAt i) b:ℝ)
/-- Coordinate inclusion. -/ def toRealVec (x : κ → ℤ) : κ → ℝ := fun b ↦ (x b:ℝ)
/-- Total mass of the variation measure. -/ def variationNorm {X : Type*} (f : X → ℂ) := ∑' x, ‖f x‖
/-- Sum of reciprocal atom scales through j. -/ def visitMass (d j : ℕ) := ∑ x ∈ range j, 1 / atomScale d (x+1)
/-- Critical weight for the local estimates. -/ def visitWeight (d j : ℕ) := 1 / (atomScale d j * visitMass d j)
open Matrix
/-- Centred Gaussian density. -/
def gaussValue (V : Matrix κ κ ℝ) (w : κ → ℝ) := exp (-(w ⬝ᵥ (V⁻¹ *ᵥ w))/2) / ((√(2*π))^Fintype.card κ * √V.det)
/-- Transposed map. -/ def angle (φ : (ι → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (i : ι) := toRealVec (φ (stepAt i)) ⬝ᵥ y
/-- Projected covariance per unit time. -/ def diffusion (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a c ↦ ∑ i, b i * (φ (stepAt i) a:ℝ) * (φ (stepAt i) c:ℝ)
/-- The phase exp(ix). -/ def wave (x : ℝ) := Complex.exp (Complex.I*x)
/-- Scaled displacement from k. -/ def modelOffset (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (u : ℝ) (k : κ → ℤ) :=
  (√u)⁻¹ • (u • realImage φ b - toRealVec k)
/-- Scaled Gaussian density. -/ def normalProfile (φ : (ι → ℤ) →+ (κ → ℤ)) (b : ι → ℝ) (u : ℝ) (k : κ → ℤ) :=
  gaussValue (diffusion φ b) (modelOffset φ b u k)
/-- Absolute column sum. -/ def columnSize (φ : (ι → ℤ) →+ (κ → ℤ)) (i : ι) := ∑ a, |(φ (stepAt i) a:ℝ)|
/-- Reciprocal of the atom scale. -/ def inverseScale (d j : ℕ) := 1 / atomScale d j
end
/-- Roots modulo a positive integer. -/ def residueRoots (P : ℤ[X]) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun a ↦ (P.map (Int.castRingHom (ZMod p))).eval a = 0
/-- Root count. -/ def rho (P : ℤ[X]) (p : ℕ) : ℕ :=
  if h : p = 0 then 0 else
    letI : NeZero p := ⟨h⟩
    (residueRoots P p).card
/-- Factor count over ℚ. -/ def factorCount (P : ℤ[X]) : ℕ := (normalizedFactors (P.map (Int.castRingHom ℚ))).card
/-- Prime cutoff at time t. -/ def cutAt (X t : ℝ) := X ^ exp (-t)
/-- Primes in (x,y]. -/ def primeBand (x y : ℝ) : Finset ℕ := ⌊y⌋₊.primesLE \ ⌊x⌋₊.primesLE
/-- Expected number of roots per residue. -/ def primeRate (P : ℤ[X]) (p : ℕ) : ℝ≥0 := (rho P p : ℝ≥0) / p
/-- Separable polynomials of positive degree. -/
structure Family {ι : Type*} (P : ι → ℤ[X]) : Prop where
  degree : ∀ i, 0 < (P i).natDegree
  separable : ∀ i, ((P i).map (Int.castRingHom ℚ)).Separable
/-- Rates over the index set. -/ def multiplicity {ι : Type*} (P : ι → ℤ[X]) (i : ι) : ℝ := factorCount (P i)
section
variable {I : Type z} {J : I → Type u} {D' : Type*}
/-- Flatten a block family. -/ def joinBlocks {α : Type*} (x : ∀ i, J i → α) : (Σ i, J i) → α := fun p ↦ x p.1 p.2
/-- Uniform mean of a complex test. -/ def sampleMean (E : Finset D') (f : D' → ℂ) := (∑ x ∈ E, f x) / E.card
end
namespace Relative
/-- Mean over one period. -/ def density (q : ℕ) (f : ℕ → ℝ) := (∑ z ∈ range q, f z) / q
/-- Uniform real average. -/ def average {α : Type*} (S : Finset α) (f : α → ℝ) := (∑ z ∈ S, f z) / S.card
/-- Sieve error at parameter u. -/ def loss (c u : ℝ) := exp (-(c*u*log (2+u)))
end Relative
/-! ## Matching and conditional arithmetic laws -/
namespace Matching
variable {α β γ : Type*} {μ f : α → ℝ} {ν : β → ℝ}
/-- Finite nonnegative mass. -/
structure Weight (f : α → ℝ) : Prop where
  pos : ∀ a, 0 ≤ f a
  sum : Summable f
/-- Partial coupling, with residual masses on the two sides. -/
structure Allocation (μ : α → ℝ) (ν : β → ℝ) where
  left : α → ℝ
  right : β → ℝ
  flow : α → β → ℝ
  lw : Weight left
  rw : Weight right
  pos : ∀ a b, 0 ≤ flow a b
  row : ∀ a, HasSum (flow a) (μ a - left a)
  col : ∀ b, HasSum (fun a ↦ flow a b) (ν b - right b)
variable (R : Allocation μ ν)
/-- Match only equal labels. -/ def Allocation.Same (A : α → γ) (B : β → γ) := ∀ a b, A a ≠ B b → R.flow a b = 0
/-- At each label one entire side is matched within that label. -/ def Allocation.Saturated (A : α → γ) (B : β → γ) :=
  ∀ c, (∀ a, A a = c → R.left a = 0 ∧ ∀ b, B b ≠ c → R.flow a b = 0) ∨
  (∀ b, B b = c → R.right b = 0 ∧ ∀ a, A a ≠ c → R.flow a b = 0)
/-- Both residuals vanish. -/ def Allocation.Complete := (∀ a, R.left a = 0) ∧ ∀ b, R.right b = 0
/-- Restrict mass to an event. -/ def part (f : α → ℝ) (H : α → Prop) (a : α) := if H a then f a else 0
/-- Mass of the event. -/ def prob (f : α → ℝ) (H : α → Prop) := ∑' a, part f H a
/-- Joint mass of matched points. -/ def Allocation.law (R : Allocation μ ν) := Function.uncurry R.flow
/-- Complete matching saturating the diagonal. -/ def Maximal (R : Allocation μ f) := R.Complete ∧ R.Saturated id id
variable {ι : Type*} [Fintype ι]
/-- Euclidean length. -/ def euclid (v : ι → ℝ) := √(∑ i, (v i)^2)
end Matching
namespace Valuations
open Relative Matching
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ} {p : ℕ} {T W E : Finset ℕ}
variable {D : Type*} [AddCommGroup D]
/-- Shifted value. -/ def value {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ) (i : ι) := (P i).eval ((z:ℤ)+s i)
/-- Prime valuation of the absolute value. -/
def order {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (z p : ℕ) (i : ι) := (value P s z i).natAbs.factorization p
/-- Exclude zero values. -/ def Good {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ) := ∀ i, value P s z i ≠ 0
/-- Largest prescribed valuation. -/ def high (u : ι → ℕ) := univ.sup u
/-- Indicator. -/ def flag (H : Prop) : ℝ := if H then 1 else 0
/-- Exact valuation constraints at one prime. -/ def Cell {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ)
    (u : ι → ℕ) (z : ℕ) : Prop := ∀ i, (p:ℤ)^u i ∣ value P s z i ∧ ¬(p:ℤ)^(u i+1) ∣ value P s z i
/-- Local density. -/ def exactMass (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (u : ι → ℕ) :=
  density (p^(high u+1)) (fun z ↦ flag (Cell P s p u z))
/-- Product of maximal prime powers. -/ def cost (T : Finset ℕ) (v : ℕ → ι → ℕ) := ∏ p ∈ T, p ^ high (v p)
/-- Nonzero sample. -/ def sample {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (N : ℕ) := (range N).filter (Good P s)
/-- Valuations on a set of primes. -/
def listing {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (T : Finset ℕ) (z : ℕ) (p : T) := order P s z p
/-- Independent local model. -/
def distribution (P : ι → ℤ[X]) (s : ι → ℤ) (T : Finset ℕ) (a : T → ι → ℕ) := ∏ p : T, exactMass P s p (a p)
/-- Sample after prescribing the valuations on S. -/ def conditioned {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ)
    (N : ℕ) (S : Finset ℕ) (v : ℕ → ι → ℕ) := (sample P s N).filter (fun z ↦ ∀ p ∈ S, order P s z p = v p)
/-- Primes below or at the last cutoff. -/ def frozen (L M : ℝ) := ⌊cutAt (exp L) M⌋₊.primesLE
/-- Primes counted by the final time. -/ def observed (L M B : ℝ) := primeBand (cutAt (exp L) M) (exp (L * B))
/-- Restrict a list. -/ def project {α : Type*} (h : T ⊆ W) (f : W → α) (p : T) : α := f ⟨p,h p.2⟩
/-- Uniform mass. -/ def uniform (S : Finset ℕ) (z : ℕ) : ℝ := flag (z ∈ S) / S.card
/-- Downward closure within W. -/ def initial (T W : Finset ℕ) := ∀ p ∈ T, ∀ q ∈ W, q ≤ p → q ∈ T
/-- Matching of the arithmetic sample to the model, maximal on every initial segment. -/
structure Matched (P : ι → ℤ[X]) (s : ι → ℤ) (E W : Finset ℕ) where
  plan : Allocation (uniform E) (distribution P s W)
  positive : 0 < E.card
  prime : ∀ p ∈ W, p.Prime
  full : plan.Complete
  saturates : ∀ T (h : T ⊆ W), initial T W →
    plan.Saturated (listing P s T) (project h)
/-- Sum of scores above a moving cutoff. -/ def cutSum {ι : Type*} (L t : ℝ) (F : ℕ → (ι → ℕ) → D) (a : W → ι → ℕ) :=
  ∑ p : W, if cutAt (exp L) t < p.val then F p (a p) else 0
/-- Sample minus model. -/ def gap {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ)
    (F : ℕ → (ι → ℕ) → D) (z : ℕ × (W → ι → ℕ)) := cutSum L t F (listing P s W z.1) - cutSum L t F z.2
/-- Nonzero values up to exp(LB) in absolute value. -/ def BoundedValues {ι : Type*} (P : ι → ℤ[X])
    (s : ι → ℤ) (E : Finset ℕ) (L B : ℝ) := ∀ z ∈ E, Good P s z ∧ ∀ i, ((value P s z i).natAbs:ℝ) ≤ exp (L*B)
/-- Sum of absolute valuation differences. -/ def distance (a b : W → ι → ℕ) := ∑ p : W, ∑ i, |(a p i:ℝ) - b p i|
/-- Total discrepancy over observed primes. -/
def discrepancy (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ × (W → ι → ℕ)) := distance (listing P s W z.1) z.2
/-- No shared root. -/ def separated {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) :=
  ∀ (z : ℕ) (i j : ι), (p:ℤ) ∣ value P s z i → (p:ℤ) ∣ value P s z j → i = j
/-- Poisson rates. -/ def hitRate {ι : Type*} (P : ι → ℤ[X]) (p : ℕ) (i : ι) := primeRate (P i) p
/-- Product Poisson law at p. -/ def poissonList (P : ι → ℤ[X]) (p : ℕ) := poissonWeight (hitRate P p)
/-- Maximal coupling at one prime. -/
structure Link (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) where
  plan : Allocation (exactMass P s p) (poissonList P p)
  maximal : Maximal plan
section
variable (R : Link P s p)
/-- First marginal. -/ theorem Link.row (a : ι → ℕ) :
    HasSum (R.plan.flow a) (exactMass P s p a) := by
  have he := R.plan.row a
  rwa [R.maximal.1.1,sub_zero] at he
/-- Second marginal. -/ theorem Link.col (b : ι → ℕ) :
    HasSum (fun a ↦ R.plan.flow a b) (poissonList P p b) := by
  have he := R.plan.col b
  rwa [R.maximal.1.2,sub_zero] at he
end
section
variable {α β κ ι : Type*} [Fintype ι]
/-- Nonnegative product mass formula on arbitrary discrete spaces. -/
theorem pi_mass {u : ι → α → ℝ} {v : ι → ℝ} (hu : ∀ i x, 0 ≤ u i x) (h : ∀ i, HasSum (u i) (v i)) :
    HasSum (fun x : ι → α ↦ ∏ i, u i (x i)) (∏ i, v i) :=
  PolynomialVisits.Valuations.pi_mass hu h
end
/-- Independent Poisson array. -/
def poissonArray (P : ι → ℤ[X]) (W : Finset ℕ) (b : W → ι → ℕ) := ∏ p : W, poissonList P p (b p)
/-- Product of the local couplings. -/ def combined (R : ∀ p : W, Link P s p) :
    Allocation (distribution P s W) (poissonArray P W) where
  left _ := 0
  right _ := 0
  flow a b := ∏ p : W, (R p).plan.flow (a p) (b p)
  lw := ⟨fun _ ↦ le_rfl,summable_zero⟩
  rw := ⟨fun _ ↦ le_rfl,summable_zero⟩
  pos a b := prod_nonneg fun p _ ↦ (R p).plan.pos _ _
  row a := by
    rw [sub_zero]
    exact pi_mass (ι := W) (α := ι → ℕ)
      (u := fun p u ↦ (R p).plan.flow (a p) u) (v := fun p ↦ exactMass P s p (a p))
      (fun p u ↦ (R p).plan.pos (a p) u) (fun p ↦ (R p).row (a p))
  col b := by
    rw [sub_zero]
    exact pi_mass (ι := W) (α := ι → ℕ)
      (u := fun p u ↦ (R p).plan.flow u (b p)) (v := fun p ↦ poissonList P p (b p))
      (fun p u ↦ (R p).plan.pos u (b p)) (fun p ↦ (R p).col (b p))
/-- Arrays indexed by primes and polynomials. -/ abbrev ListSpace (ι : Type*) (W : Finset ℕ) := W → ι → ℕ
/-- Join through the common model list. -/
structure WithCounts (R : Matched P s E W) where
  sites : ∀ p : W, Link P s p
  joint : Allocation R.plan.law (combined sites).law
  full : joint.Complete
  agrees : joint.Same Prod.snd Prod.fst
/-- Shifts of height at most exp(CL). -/ def ShiftBound (s : ι → ℤ) (C L : ℝ) := ∀ i, |(s i:ℝ)| ≤ exp (C*L)
/-- Shift the argument. -/ def translated (P : ι → ℤ[X]) (s : ι → ℤ) (i : ι) := taylor (s i) (P i)
/-- Pairwise coprimality after shifting. -/ def RelativelyPrime (P : ι → ℤ[X]) (s : ι → ℤ) := Pairwise (fun i j ↦
  IsCoprime ((translated P s i).map (Int.castRingHom ℚ)) ((translated P s j).map (Int.castRingHom ℚ)))
/-- Nonzero multiple of every common-root prime. No composite test is imposed. -/
def Carrier (P : ι → ℤ[X]) (s : ι → ℤ) (d : ℕ) := d ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬p ∣ d → separated P s p
/-- Choose multiplicity or a single hit. -/ def count (m : Bool) (x : ℕ) := if m then x else min x 1
/-- Local count vector. -/ def score {ι : Type*} (m : ι → Bool) (_ : ℕ) (u : ι → ℕ) (i : ι) : ℤ := count (m i) (u i)
/-- Geometric series of ratio exp(−c). -/ def expSeries (c : ℝ) := (1 - exp (-c))⁻¹
/-- Arithmetic average. -/ def complexMean (E : Finset ℕ) (F : ℕ → ℂ) := (∑ z ∈ E, F z) / E.card
/-- Count vector at time t. -/ def vector {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (L B t : ℝ) (m : ι → Bool) (x : ℕ) :=
  ∑ p ∈ observed L t B, score m p (order P s x p)
/-- Nominal rate at j. -/ def targetRate {ι : Type*} (P : ι → ℤ[X]) (j : ℕ) (i : ι) : ℝ≥0 := factorCount (P i) * j
/-- Sample size, shifts, coprimality, range of values and feasibility of the prescription. -/
structure Setting (P : ι → ℤ[X]) (s : ι → ℤ) (v : ℕ → ι → ℕ) (N : ℕ)
    (H₀ σ B L M : ℝ) : Prop where
  shifts : ShiftBound s H₀ L
  coprime : RelativelyPrime P s
  interval : exp (σ*L) ≤ (N:ℝ)
  bounded : BoundedValues P s (conditioned P s N (frozen L M) v) L B
  cutoff : 3/2 ≤ cutAt (exp L) M
  size : (cost (frozen L M) v:ℝ) ≤ exp (σ*L/100)
  possible : ∀ p ∈ frozen L M, 0 < exactMass P s p (v p)
/-- The cutoff is large or the exceptional primes have a bounded carrier. -/ def goodTime {ι : Type*}
    (P : ι → ℤ[X]) (s : ι → ℤ) (A L t : ℝ) := L^2 ≤ cutAt (exp L) t ∨ ∃ d : ℕ, Carrier P s d ∧ log d ≤ A
/-- Coordinate average. -/ def actualMean {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (i : ι) := average E (fun x ↦ (vector P s L B t m x i:ℝ))
/-- Counts in the nonnegative lattice. -/ def raw {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (L B t : ℝ) (m : ι → Bool)
    (x : ℕ) (i : ι) := ∑ p ∈ observed L t B, count (m i) (order P s x p i)
/-- Empirical probability. -/ def frequency (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ) (m : ι → Bool)
    (u : ι → ℕ) := average E (fun x ↦ flag (raw P s L B t m x = u))
omit [Fintype ι] in
/-- The arithmetic means are nonnegative. -/
theorem actualMean_nonneg (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ)
    (L B t : ℝ) (m : ι → Bool) (i : ι) : 0 ≤ actualMean P s E L B t m i :=
  PolynomialVisits.Valuations.actualMean_nonneg P s E L B t m i
/-- Rates of the matching independent Poisson law. -/ def meanRate {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ)
    (E : Finset ℕ) (L B t : ℝ) (m : ι → Bool) (i : ι) : ℝ≥0 := ⟨_,actualMean_nonneg P s E L B t m i⟩
/-- Entropy budget and its two consequences for total variation. -/
def EntropyOn {Y : Type*} (p q : ℕ → Y → ℝ) (S : Finset ℕ) (Q : ℝ) := (∀ j ∈ S, FiniteKL (p j) (q j)) ∧
  (∑ j ∈ S, TV (p j) (q j)^2 ≤ ∑ j ∈ S, KL (p j) (q j)) ∧ (∑ j ∈ S, KL (p j) (q j) ≤ Q) ∧
  ∀ ε : ℝ, 0 < ε → ((S.filter (fun j ↦ ε < TV (p j) (q j))).card:ℝ) ≤ Q/ε^2
/-- Empirical law at j+α. -/ def gridFreq (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (j : ℕ) := frequency P s E L B (j+α) m
/-- Mean vector at j+α. -/ def gridMean (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (j : ℕ) := meanRate P s E L B (j+α) m
/-- Integer cube of radius x. -/ def shiftBox (ι : Type*) [Fintype ι] [DecidableEq ι] (x : ℝ) :=
  Fintype.piFinset (fun _ : ι ↦ Icc (-(⌊x⌋₊:ℤ)) (⌊x⌋₊:ℤ))
/-- Exponential rate left after truncation. -/ def remainderRate (c : ℝ) := c*log 2/4
/-- Cost of a polynomial factor of degree n. -/
def growthCost (n : ℕ) (c : ℝ) := (2 / remainderRate c)^n * n.factorial * exp (remainderRate c)
/-- Weighted one-prime law. -/
def change (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (f : (ι → ℕ) → ℝ) (u : ι → ℕ) := exactMass P s p u * f u
/-- Bound for the reciprocal local normalizer. -/ def baseCost (C R : ℝ) := 2 * exp (R * ((⌈2*C⌉₊ : ℝ) + 1))
/-- Mass after reweighting. -/
def normalization (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (f : (ι → ℕ) → ℝ) := ∑' u, change P s p f u
/-- Absolute sum of the tilts. -/ def tiltRadius (θ : ι → ℝ) := ∑ i, |θ i|
/-- Sum of positive tilts on multiplicity coordinates. -/
def lambdaPlus (m : ι → Bool) (θ : ι → ℝ) := ∑ i, if m i then max (θ i) 0 else 0
/-- Local exponential weight. -/ def primeBias (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ) (p : ℕ) (u : ι → ℕ) :=
  if cutAt (exp L) t < (p:ℝ) then exp (toRealVec (score m p u) ⬝ᵥ θ) else 1
/-- Local log transform. -/ def primeK (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ) (p : ℕ) :=
  log (normalization P s p (primeBias L t m θ p))
/-- Model log transform over T. -/ def cumulant (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ)
    (T : Finset ℕ) := ∑ p : T, primeK P s L t m θ p
/-- Cost of absorbing exp(Dx) in the tail bound. -/ def linearCost (c D : ℝ) := exp (D * exp (2*D/c))
/-- Polynomial and exponential loss. -/ def chargeCost (d : ℕ) (c D : ℝ) := linearCost c D * growthCost d (c/2)
/-- Constant for the higher prime powers. -/ def highCost (ι : Type*) [Fintype ι] := (8:ℝ) + 2 * Fintype.card ι
/-- Cost of the small-tilt Taylor remainder. -/
def smallCost (ι : Type*) [Fintype ι] (C : ℝ) := (highCost ι+(1+Fintype.card ι)) * (C * (1/(1-3/4)) * ((3/2)^2+3/2))
/-- Normalizer increment. -/ def smallBaseCost (ι : Type*) [Fintype ι] (C : ℝ) := 3*smallCost ι C + Fintype.card ι*C*2
/-- Error constant for the local logarithm. -/
def logCost (ι : Type*) [Fintype ι] (C : ℝ) := baseCost C (1/8) * (smallBaseCost ι C)^2 + smallCost ι C
/-- Logarithmic error bound for one block. -/
def rowLogCost (ι : Type*) [Fintype ι] (C D : ℝ) := logCost ι C * (2+D) + Fintype.card ι * D * 2
end Valuations
namespace Matching
open Valuations Relative
variable {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Inner boundary. -/ def edge (S : Finset (κ → ℤ)) := S.filter (fun k ↦ ∃ i, k + stepAt i ∉ S ∨ k - stepAt i ∉ S)
/-- Local approximation with tail and shift estimates at k. -/
structure PointBound (μ : Ω → ℝ) (X Y : Ω → κ → ℤ) (D : Ω → ℝ)
    (U R t d C : ℝ) (k : κ → ℤ) (W : ℝ) : Prop where
  wt : 0 ≤ W
  size : 0 ≤ C
  drift : 0 ≤ R
  time : 1 ≤ t
  rate : 0 < d
  local_error : √t * |prob μ (fun z ↦ Y z = k) - W| ≤ C * W
  upper : prob μ (fun z ↦ X z = k) ≤ C * W
  tight : ∀ x : ℝ, 0 ≤ x → x ≤ t^2 → prob μ (fun z ↦ Y z = k ∧ x ≤ D z) ≤ C * W * loss d x
  shift : ∀ x : ℝ, 0 ≤ x → x ≤ t^2 → ∀ w ∈ shiftBox κ (U*x),
    prob μ (fun z ↦ Y z = k + w ∧ x ≤ D z) ≤ C * W * (exp (R*x) * loss d x)
  late : prob μ (fun z ↦ t^2 ≤ D z) ≤ C * W
/-- Cost of all possible steps. -/
def stepCost (κ : Type*) [Fintype κ] (U R d : ℝ) := (1+U)^Fintype.card κ * chargeCost (Fintype.card κ) d R
/-- Constant for the boundary term. -/
def edgePrice (κ : Type*) [Fintype κ] (U R d C : ℝ) := C * (1 + stepCost κ U R d * expSeries (remainderRate (d/2)))
/-- Closed lattice box. -/ def latticeBox (lo hi : κ → ℤ) := Fintype.piFinset fun i ↦ Icc (lo i) (hi i)
/-- Number of points along a nonempty side. -/ def thickness (lo hi : κ → ℤ) (i : κ) : ℝ := hi i - (lo i:ℝ) + 1
/-- Sum of inverse side lengths. -/ def sideRate (lo hi : κ → ℤ) := ∑ i, (thickness lo hi i)⁻¹
end Matching
/-! ## Visits and the limiting random measures -/
namespace Occupation
open Matrix
open scoped unitInterval
variable {ι κ : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
/-- Indicator of a visit. -/
def point {Ω E : Type*} (Y : ℕ → Ω → E) (k : ℕ → E) (j : ℕ) (ω : Ω) : ℝ := if Y j ω = k j then 1 else 0
/-- Weighted number of visits. -/ def countAt {Ω E : Type*} (Y : ℕ → Ω → E) (k : ℕ → E) (w : ℕ → ℝ) (T : ℕ) (ω : Ω) :=
  ∑ j ∈ Icc 1 T, w j * point Y k j ω
/-- Density at zero. -/ def center [DecidableEq κ] (V : Matrix κ κ ℝ) := gaussValue V 0
variable [DecidableEq κ]
/-- Stay within R of the linear path. -/ def Central {κ : Type*} [Fintype κ] (m : κ → ℝ)
    (R : ℝ) (k : ℕ → κ → ℤ) (T : ℕ) := ∀ j ∈ Icc 1 T, ‖(j:ℝ) • m - toRealVec (k j)‖ ≤ R
/-- Number of visits divided by the visit mass. -/
def ratio {Ω E : Type*} (d : ℕ) (Y : ℕ → Ω → E) (k : ℕ → E) (T : ℕ) (ω : Ω) := countAt Y k 1 T ω / visitMass d T
/-- Threshold test for the normalized number of visits. -/ def aboveMean {Ω E : Type*} (d : ℕ)
    (Z : ℕ → Ω → E) (k : ℕ → E) (T : ℕ) (A : ℝ) (ω : Ω) : ℂ := if A < ratio d Z k T ω then 1 else 0
/-- Raw moment. -/ def power (μ : Measure ℝ) (q : ℕ) := ∫ x, x^q ∂μ
/-- Gamma distribution with shape a and rate one. -/ def gammaLaw (a : ℝ) (ha : 0 < a) : ProbabilityMeasure ℝ :=
  ⟨gammaMeasure a 1,isProbabilityMeasure_gammaMeasure ha one_pos⟩
/-- Product probability measure. -/ def productLaw (Q : ι → ProbabilityMeasure ℝ) : ProbabilityMeasure (ι → ℝ) :=
  ⟨Measure.pi (fun i ↦ (Q i : Measure ℝ)),by infer_instance⟩
/-- Independent gamma laws of rate one. -/ def productGamma (c : ι → ℝ)
    (hc : ∀ a, 0 < c a) : ProbabilityMeasure (ι → ℝ) := productLaw (fun a ↦ gammaLaw (c a) (hc a))
/-- Unit exponential. -/ def expLaw : ProbabilityMeasure ℝ := ⟨expMeasure 1,isProbabilityMeasure_expMeasure one_pos⟩
/-- Law of the absolute standard normal divided by r. -/ def folded (r : ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ) (fun x ↦ |x|/r)
variable {S E : Type*} [MeasurableSpace E] [Zero E]
/-- Uniform sample law, δ₀ on the empty set. -/ def empirical (s : Finset S) (X : S → E) : ProbabilityMeasure E :=
  ⟨if s.Nonempty then (s.card:ℝ≥0∞)⁻¹ • ∑ z ∈ s, Measure.dirac (X z)
    else Measure.dirac 0,by
    split
    next h =>
      constructor
      have hp : (s.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
      rw [_root_.smul_apply,_root_.sum_apply]
      simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),sum_const,nsmul_eq_mul,
        mul_one,smul_eq_mul]
      exact ENNReal.inv_mul_cancel hp (by finiteness)
    next => infer_instance⟩
/-- Admissible powers for the displacement. -/
structure Powers (A : Finset ℝ) : Prop where
  half : 1/2 ∈ A
  range : ∀ a ∈ A, 0 < a ∧ a ≤ 1/2
section
variable {κ : Type*}
/-- Exponents on which the coefficients differ, together with zero. -/
def differenceSet (A : Finset ℝ) (p r : ℝ → κ → ℝ) := insert 0 (A.filter fun a ↦ p a ≠ r a)
/-- Largest differing exponent or zero. -/
def separation (A : Finset ℝ) (p r : ℝ → κ → ℝ) := (differenceSet A p r).max' ⟨0,mem_insert_self ..⟩
/-- Displacement given by a finite sum of powers. -/
def curve (A : Finset ℝ) (p : ℝ → κ → ℝ) (n : ℕ) := ∑ a ∈ A, ((n:ℝ)^a) • p a
end
/-- Half the inverse covariance quadratic form. -/
def gaussianEnergy (V : Matrix κ κ ℝ) (w : κ → ℝ) := w ⬝ᵥ (V⁻¹ *ᵥ w) / 2
/-- Ratio of the displaced to the central density. -/
def rho (V : Matrix κ κ ℝ) (w : κ → ℝ) := exp (-gaussianEnergy V w)
/-- The ratio is positive. -/ theorem rho_pos (V : Matrix κ κ ℝ) (w : κ → ℝ) : 0 < rho V w := exp_pos _
/-- Stay within R of the displaced path. -/ def Follows (A : Finset ℝ) (m : κ → ℝ) (p : ℝ → κ → ℝ)
    (R : ℝ) (k : ℕ → κ → ℤ) (T : ℕ) := ∀ j ∈ Icc 1 T, ‖(j:ℝ) • m + curve A p j - toRealVec (k j)‖ ≤ R
/-- Nonnegative bounded test on the unit interval, continuous almost everywhere there. -/
structure Probe (h : ι → ℝ → ℝ) (H : ℝ) : Prop where
  size : 0 ≤ H
  measurable : ∀ a, Measurable (h a)
  range : ∀ a, ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ h a u ∧ h a u ≤ H
  continuous : ∀ a, ∀ᵐ u : ℝ ∂volume, u ∈ Set.Ioo (0:ℝ) 1 → ContinuousAt (h a) u
/-- Logarithmic time. -/ def instant (T j : ℕ) := log (j:ℝ) / log (T:ℝ)
/-- Shape parameters of the limiting masses. -/
def shapes (V : Matrix κ κ ℝ) (p : ι → ℝ → κ → ℝ) (a : ι) := rho V (p a (1/2))
section
variable {κ : Type*}
/-- Shared part of the logarithmic time scale. -/
def overlap (A : Finset ℝ) (p : ι → ℝ → κ → ℝ) (a b : ι) := 1 - 2*separation A (p b) (p a)
end
/-- Contribution of target a. -/ def bonus (c : ι → ℝ) (h L : ι → ℝ → ℝ) (a : ι) (u : ℝ) := c a * h a u * L a u
/-- Sum over the targets. -/ def opening (c : ι → ℝ) (h L : ι → ℝ → ℝ) (u : ℝ) := ∑ a, bonus c h L a u
section
variable {X : Type*} [MeasurableSpace X]
/-- Laplace functional of Q. -/ def functional (Q : ProbabilityMeasure X) (h : X → ℝ) := ∫ x, exp (-h x) ∂Q
end
/-- Scale column b by v b. -/
def weighted (D : ι → ι → ℝ) (v : ι → ℝ) : Matrix ι ι ℝ := Matrix.of (fun a b ↦ D a b * v b)
/-- Matrix pencil of the overlap kernel. -/
def stepMatrix (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (z u : ℝ) := 1 - z • weighted D (fun a ↦ u * h a u)
/-- Inverse applied to the vector of ones. -/
def response (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (z : ℝ) (a : ι) (u : ℝ) := ((stepMatrix D h z u)⁻¹).mulVec 1 a
/-- Laplace transform prescribed by the matrix formula. -/ def transform (c : ι → ℝ) (D : ι → ι → ℝ)
    (h : ι → ℝ → ℝ) := exp (-(∫ u in Set.Ioo 0 1, opening c h (response D h (-1)) u))
section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]
/-- Evaluation measurability on finite measures agrees with the Borel structure. -/
theorem mass_borel : BorelSpace (FiniteMeasure X) :=
  PolynomialVisits.Occupation.mass_borel
/-- The weak topology on these measures is second countable. -/
theorem mass_countable : SecondCountableTopology (FiniteMeasure X) :=
  PolynomialVisits.Occupation.mass_countable
end
attribute [local instance] mass_borel mass_countable
variable {Ω F J : Type*}
/-- Project onto the unit interval. -/ def clamp (u : ℝ) : I := Set.projIcc 0 1 zero_le_one u
/-- Normalized point measure of visit times. -/
def visitMeasure (Y : ℕ → Ω → F) (k : ℕ → F) (T : ℕ) (M : ℝ) (x : Ω) : FiniteMeasure I :=
  ⟨∑ j ∈ Icc 1 T, ENNReal.ofReal (point Y k j x / M) •
    Measure.dirac (clamp (instant T j)),by
      constructor
      rw [_root_.sum_apply]
      simp only [_root_.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
        smul_eq_mul,mul_one]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
/-- Vector of visit measures. -/
def visits (Y : ℕ → Ω → F) (k : ι → ℕ → F) (T : ℕ) (M : ℝ) (x : Ω) (a : ι) := visitMeasure Y (k a) T M x
/-- Integrate a test against the vector of measures. -/
def evalProbe (h : ι → ℝ → ℝ) (μ : ι → FiniteMeasure I) := ∑ a, ∫ t : I, h a t ∂(μ a : Measure I)
/-- The matrix formula holds for every probe. -/ def HasTransform (Q : ProbabilityMeasure (ι → FiniteMeasure I))
    (c : ι → ℝ) (D : ι → ι → ℝ) := ∀ {h H}, Probe h H → functional Q (evalProbe h) = transform c D h
/-- Retain only targets in group j. -/
def groupView (r : ι → J) (j : J) (μ : ι → FiniteMeasure I) (a : {a // r a = j}) := μ a
end Occupation
/-! ## One experiment and a sequence of experiments -/
namespace Blocks
open Matching Valuations Occupation
variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
variable {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ} {N : I → ℕ}
variable {m : ∀ i, J i → Bool} {L M B H σ α A : ℝ} {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
attribute [local instance] mass_borel mass_countable
/-- Uniform bounds indexed by block. -/
structure Constants (I : Type*) where
  roots : I → ℝ
  carriers : I → ℝ
  rates : I → ℝ
  small : I → ℕ
/-- All blocks satisfy the arithmetic hypotheses. -/ def Samples (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (v₀ : ∀ i, ℕ → J i → ℕ) (N : I → ℕ) (H σ B L M : ℝ) := ∀ i, Setting (P i) (s i) (v₀ i) (N i) H σ B L M
/-- Conditioned sample in a block. -/ def cell {ι : Type*} [Fintype ι] (P : ι → ℤ[X]) (s : ι → ℤ) (v₀ : ℕ → ι → ℕ)
    (N : ℕ) (L M : ℝ) := conditioned P s N (frozen L M) v₀
/-- Admissible time for every block. -/
def eligible (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (A L t : ℝ) := ∀ i, goodTime (P i) (s i) A L t
/-- Observation times j+α. -/ def grid (S : Finset ℕ) (n : ℕ) (M α : ℝ) := 0 ≤ α ∧ α ≤ 1 ∧ (n:ℝ)+α ≤ M ∧ S ⊆ Icc 1 n
/-- Admissible at every observation. -/ def admissible (P : ∀ i, J i → ℤ[X])
    (s : ∀ i, J i → ℤ) (S : Finset ℕ) (A L α : ℝ) := ∀ j ∈ S, eligible P s A L (j+α)
/-- One simultaneous coupling for all thresholds. -/
structure Coupling (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (v₀ : ∀ i, ℕ → J i → ℕ)
    (N : I → ℕ) (L M B : ℝ) where
  plans : ∀ i, Valuations.Matched (P i) (s i) (cell (P i) (s i) (v₀ i) (N i) L M)
    (observed L M B)
  counts : ∀ i, WithCounts (plans i)
/-- Independent sample space. -/ def cells (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (v₀ : ∀ i, ℕ → J i → ℕ)
    (N : I → ℕ) (L M : ℝ) := Fintype.piFinset (fun i ↦ cell (P i) (s i) (v₀ i) (N i) L M)
/-- Joint count vector. -/ def vectors (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L B t : ℝ)
    (m : ∀ i, J i → Bool) (x : I → ℕ) := joinBlocks (fun i ↦ vector (P i) (s i) L B t (m i) (x i))
/-- Factor counts indexed by all coordinates. -/
def slopes (P : ∀ i, J i → ℤ[X]) := joinBlocks (fun i ↦ multiplicity (P i))
section
variable [DecidableEq I] [∀ i, DecidableEq (J i)] [DecidableEq κ]
variable (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (v₀ : ∀ i, ℕ → J i → ℕ) (N : I → ℕ) (E : Finset (I → ℕ))
variable (L M B t α : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
/-- Probability of a projected level. -/
def proportion (k : κ → ℤ) := (∑ x ∈ E, if φ (vectors P s L B t m x) = k then (1:ℝ) else 0) / E.card
/-- Normalized local error. -/ def gapAt (j : ℕ) (k : κ → ℤ) :=
  atomScale (Fintype.card κ) j * proportion P s E L B (j+α) m φ k - normalProfile φ (slopes P) j k
/-- Local error with one common test. -/ def gapTest (f : (I → ℕ) → ℂ) (j : ℕ) (k : κ → ℤ) :=
  (atomScale (Fintype.card κ) j : ℂ) * sampleMean E (fun x ↦ if φ (vectors P s L B (j+α) m x) = k then f x else 0) -
    (normalProfile φ (slopes P) j k : ℂ) * sampleMean E f
/-- Uniform local bounds, with and without a test. -/ def LocalOn (S : Finset ℕ) (Q R : ℝ) :=
  (∑ j ∈ S, inverseScale (Fintype.card κ) j * (⨆ k, |gapAt P s E L B α m φ j k|^2) ≤ Q) ∧ ∀ f : (I → ℕ) →
  ℂ, (∀ a ∈ E, ‖f a‖ ≤ 1) → ∑ j ∈ S, visitWeight (Fintype.card κ) j * (⨆ k, ‖gapTest P s E L B α m φ f j k‖^2) ≤ R
/-- Group the coordinates by block. -/ def reblock (J : I → Type u) : ((Σ i, J i) → ℕ) ≃ (∀ i, J i → ℕ) where
  toFun x i b := x ⟨i,b⟩
  invFun x b := x b.1 b.2
  left_inv _ := rfl
  right_inv _ := rfl
/-- Independent product law. -/ def bundle (p : ∀ i, (J i → ℕ) → ℝ) (x : (Σ i, J i) → ℕ) := ∏ i, p i (reblock J x i)
/-- Actual count law. -/
def rawLaw (j : ℕ) := bundle (fun i ↦ gridFreq (P i) (s i) (cell (P i) (s i) (v₀ i) (N i) L M) L B α (m i) j)
/-- Coordinates of the true mean. -/
def means (j : ℕ) := joinBlocks (fun i ↦ gridMean (P i) (s i) (cell (P i) (s i) (v₀ i) (N i) L M) L B α (m i) j)
/-- Nominal Poisson rates. -/ def targets (j : ℕ) := joinBlocks fun i ↦ targetRate (P i) j
/-- Joint law of counts weighted by the test. -/ def density (f : (I → ℕ) → ℂ) (j : ℕ) (x : (Σ i, J i) → ℤ) :=
  sampleMean E (fun y ↦ if vectors P s L B (j+α) m y = x then f y else 0)
/-- Difference from the nominal weighted law. -/ def discrepancyAt (f : (I → ℕ) → ℂ) (j : ℕ) (x : (Σ i, J i) → ℤ) :=
  density P s E L B α m f j x - sampleMean E f * qC (targets P j) x
/-- Variation and square bounds for the projected differences and Stein remainders. -/
def SteinOn (S : Finset ℕ) (Q R : ℝ) :=
  ∀ f : (I → ℕ) → ℂ, (∀ a ∈ E, ‖f a‖ ≤ 1) → ∀ i : Σ i, J i,
    let Δ := fun j ↦ delta i (discrepancyAt P s E L B α m f j)
    let D' := fun j ↦ stein i (targets P j i) (density P s E L B α m f j)
    (∀ j ∈ S, Summable (Δ j) ∧ Summable (D' j)) ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (Δ j)) ≤ Q ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (D' j)) ≤ R
end
section
variable [DecidableEq I] [∀ i, LinearOrder (J i)] [DecidableEq κ]
section
variable (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L B : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
/-- Exact linear target. -/ def centralPath (j : ℕ) := j • φ (joinBlocks (fun i a ↦ (factorCount (P i a):ℤ)))
/-- Projected process. -/ def path (j : ℕ) (x : I → ℕ) := φ (vectors P s L B j m x)
/-- Indicator of exceeding the central mean in the limit. -/ def centralTest (T : ℕ) :=
  aboveMean (Fintype.card κ) (path P s L B m φ) (centralPath P φ) T (Occupation.center (diffusion φ (slopes P)))
end
/-- Arithmetic experiment with observation horizon T and target. -/
structure Row (P : ∀ i, J i → ℤ[X]) (H σ B : ℝ) (κ : Type w) where
  L : ℝ
  M : ℝ
  T : ℕ
  s : ∀ i, J i → ℤ
  v₀ : ∀ i, ℕ → J i → ℕ
  N : I → ℕ
  mask : ∀ i, J i → Bool
  target : ℕ → κ → ℤ
  data : Samples P s v₀ N H σ B L M
  horizon : (T:ℝ) ≤ M
/-- Sample space for this experiment. -/ def Row.domain (z : Row P H σ B κ) := cells P z.s z.v₀ z.N z.L z.M
/-- Row process. -/ def Row.process (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) := path P z.s z.L B z.mask φ
/-- Distribution of the number of visits divided by W. -/ def Row.law (z : Row P H σ B κ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (W : ℝ) := empirical z.domain fun x ↦ countAt (z.process φ) z.target 1 z.T x / W
/-- Planar scale including the central density. -/ def Row.normalizer (z : Row P H σ B κ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) := Occupation.center (diffusion φ (slopes P)) * log (z.T:ℝ)
/-- Central path with a rounded square-root offset. -/ def displaced (P : ∀ i, J i → ℤ[X])
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (x : κ → ℝ) (j : ℕ) := centralPath P φ j + fun b ↦ ⌊√(j:ℝ) * x b⌋
/-- Use the displaced target. -/ def Row.atCurve (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (x : κ → ℝ) : Row P H σ B κ := {z with target := displaced P φ x}
variable {ι : Type*} [Fintype ι]
/-- Normalized numbers of visits. -/ def Row.totalVector (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (k : ι → ℕ → κ → ℤ) (x : I → ℕ) (b : ι) := countAt (z.process φ) (k b) 1 z.T x / z.normalizer φ
/-- Joint law of these totals. -/ def Row.vectorLaw (z : Row P H σ B κ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (k : ι → ℕ → κ → ℤ) := empirical z.domain (z.totalVector φ k)
/-- Random measures of visits to a family of curves. -/ def Row.measureVector (z : Row P H σ B κ)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (k : ι → ℕ → κ → ℤ) := visits (z.process φ) k z.T (z.normalizer φ)
/-- Their joint law. -/ def Row.measureLaw (z : Row P H σ B κ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (k : ι → ℕ → κ → ℤ) := empirical z.domain (z.measureVector φ k)
/-- Group by coefficient at power ½. -/ def label (p : ι → ℝ → κ → ℝ) := Set.rangeFactorization (fun a ↦ p a (1/2))
end
/-! ## Simultaneous coupling, saddle points and error bounds -/
variable {Ω : I → Type*} (G : Coupling P s v₀ N L M B)
/-- Joint density of independent samples. -/ def massProduct (f : ∀ i, Ω i → ℝ) (z : ∀ i, Ω i) := ∏ i, f i (z i)
/-- Sample and model list. -/ abbrev Pair (J : I → Type*) (L M B : ℝ) (i : I) := ℕ × ListSpace (J i) (observed L M B)
/-- Simultaneous sample and model lists. -/ abbrev Plans (J : I → Type*) (L M B : ℝ) := ∀ i, Pair J L M B i
/-- Joint probability mass. -/ def Coupling.coupled : Plans J L M B → ℝ := massProduct (fun i ↦ (G.plans i).plan.law)
/-- Extract a block. -/ def sectionAt {α : Type*} (f : (Σ i, J i) → α) (i : I) := fun j ↦ f ⟨i,j⟩
section
variable (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
/-- Sum of log transforms. -/
def fullK (θ : (Σ i, J i) → ℝ) := ∑ i, cumulant (P i) (s i) L t (m i) (sectionAt θ i) (observed L M B)
/-- Absolute valuation error in one block. -/ def errorsAt (i : I) (z : Pair J L M B i) := discrepancy (P i) (s i) z
/-- Total valuation discrepancy. -/ def totalD (z : Plans J L M B) := ∑ i, errorsAt P s L M B i (z i)
/-- Select the arithmetic side (true) or model (false). -/ def planArray (actualSide : Bool) (i : I)
    (z : Pair J L M B i) := if actualSide then listing (P i) (s i) (observed L M B) z.1 else z.2
/-- One count vector in the coupling. -/ def planCount (actualSide : Bool) (i : I) (z : Pair J L M B i) :=
  cutSum L t (Valuations.score (m i)) (planArray P s L M B actualSide i z)
/-- Projected level on either side. -/ def planLevel (actualSide : Bool) (z : Plans J L M B) :=
  φ (joinBlocks fun i ↦ planCount P s L M B t m actualSide i (z i))
/-- A score changes at a later threshold. -/ def changed (i : I) (z : Pair J L M B i) := ∃ r ∈ Set.Icc t M, ∃ F : ℕ →
  (J i → ℕ) → (J i → ℤ), Valuations.gap (P i) (s i) L r F z ≠ Valuations.gap (P i) (s i) L M F z
end
/-- No observed prime below p₀. -/ def InRange (p₀ : ℕ) (L t : ℝ) := ∀ p : ℕ, p.Prime → cutAt (exp L) t < (p:ℝ) → p₀ ≤ p
section
variable [DecidableEq I] [∀ i, DecidableEq (J i)]
section
variable (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
/-- Model transform and joint level and discrepancy estimates. -/ def LocalTilt (y : κ → ℝ) (C D₀ d : ℝ) :=
  HasSum (fun z ↦ G.coupled z * exp (toRealVec (planLevel P s L M B t m φ false z) ⬝ᵥ y))
    (exp (fullK P s L M B t m (angle φ y))) ∧ ∀ x : ℝ, 0 ≤ x → x ≤ t^2 → ∀ actualSide : Bool, ∀ k : κ → ℤ,
    (actualSide = true → radius k ≤ D₀*t ∨ y = 0) → √t ^ Fintype.card κ * prob G.coupled (fun z ↦
      planLevel P s L M B t m φ actualSide z = k ∧ x ≤ totalD P s L M B z) ≤
        C * exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y - d * x * log (2+x))
/-- Tilt multiplier. -/ def amplification (ι : Type*) [Fintype ι] (σ B : ℝ) := max 1 (4 * Fintype.card ι * B / σ)
/-- Exponential moment on either side. -/
def transform (y : κ → ℝ) (b : Bool) := ∑' z, G.coupled z * exp (toRealVec (planLevel P s L M B t m φ b z) ⬝ᵥ y)
/-- Allowed twists for both exponential moments. -/
def Domain (σ B : ℝ) (p₀ : ℕ) (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) := lambdaPlus (joinBlocks m) θ < log p₀ ∧
  ∀ i, amplification (J i) σ B * lambdaPlus (m i) (sectionAt θ i) < log p₀
/-- Log moment comparison and tilted bounds at all levels. -/ def ExponentialLaw (y : κ → ℝ) (C d : ℝ) :=
  HasSum (fun z ↦ G.coupled z * exp (toRealVec (planLevel P s L M B t m φ false z) ⬝ᵥ y))
    (exp (fullK P s L M B t m (angle φ y))) ∧
  Summable (fun z ↦ G.coupled z * exp (toRealVec (planLevel P s L M B t m φ true z) ⬝ᵥ y)) ∧
  0 < transform G t m φ y true ∧ |log (transform G t m φ y true) - fullK P s L M B t m (angle φ y)| ≤ C * ‖y‖ ∧
  ∀ x : ℝ, 0 ≤ x → x ≤ t^2 → ∀ b : Bool, ∀ k : κ → ℤ, √t ^ Fintype.card κ * prob G.coupled (fun z ↦
      planLevel P s L M B t m φ b z = k ∧ x ≤ totalD P s L M B z) ≤
        C * exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y - d * x * log (2+x))
/-- One plus the sum of absolute matrix entries. -/ def columnBudget := 1 + ∑ i, columnSize φ i
/-- Offset from linear growth. -/ def displacement (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (t : ℝ) (k : κ → ℤ) := toRealVec k - t • realImage φ (slopes P)
/-- Smaller of the quadratic and linear penalties. -/
def atomPenalty (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (t : ℝ) (k : κ → ℤ) :=
  min (euclid (displacement P φ t k) ^ 2 / t) (euclid (displacement P φ t k))
/-- Gaussian to exponential transition for both atom bounds. -/ def GaussianBound (C d : ℝ) := ∀ b : Bool, ∀ k : κ → ℤ,
    √t ^ Fintype.card κ * prob G.coupled (fun z ↦ planLevel P s L M B t m φ b z = k) ≤
      C * exp (-(d * atomPenalty P φ t k))
end
/-- Tilted rates. -/ def shifted (P : ∀ i, J i → ℤ[X]) (θ : (Σ i, J i) → ℝ) := fun i ↦ slopes P i * exp (θ i)
/-- Uniform bound for the mean correction in a block. -/
def rowPrice (c : Constants I) (B A : ℝ) (i : I) := 202 + 8*|B| + 2*|c.rates i| + 2*|c.carriers i| + |A|
/-- A carrier with bounded reciprocal prime sum in every block. -/ def Covered (P : ∀ i, J i → ℤ[X])
    (s : ∀ i, J i → ℤ) (T : Finset ℕ) (A : ℝ) := ∀ i, ∃ d : ℕ, Carrier (P i) (s i) d ∧ ∑ p ∈ T with p ∣ d, (p:ℝ)⁻¹ ≤ A
/-- Gradient of the limiting pressure. -/ def velocity (P : ∀ i, J i → ℤ[X])
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) := realImage φ (shifted P (angle φ y))
/-- Hessian of the pressure. -/ def curvature (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :=
  diffusion φ (shifted P (angle φ y))
variable [DecidableEq κ]
/-- Gaussian denominator at the saddle point. -/ def normalizer (P : ∀ i, J i → ℤ[X])
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) := √(2*π)^Fintype.card κ * √(curvature P φ y).det
/-- Local weight with the exact transform. -/ def saddleWeight (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (k : κ → ℤ) :=
  exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y) / (√t^Fintype.card κ * normalizer P φ y)
/-- Saddle equation at k. -/ def Saddle (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (t : ℝ) (k : κ → ℤ) (y : κ → ℝ) : Prop := t • velocity P φ y = toRealVec k
section
variable (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
/-- Point estimate with translated discrepancy bounds. -/ def FirstLevel (y : κ → ℝ) (k : κ → ℤ) (E d C : ℝ) :=
  PointBound G.coupled (planLevel P s L M B t m φ true) (planLevel P s L M B t m φ false)
    (totalD P s L M B) (columnBudget φ) E t d C k (saddleWeight P s L M B t m φ y k) ∧ ∀ k' : κ → ℤ, √t *
    |prob G.coupled (fun z ↦ planLevel P s L M B t m φ false z = k) - exp ((toRealVec k' - toRealVec k) ⬝ᵥ y) *
      prob G.coupled (fun z ↦ planLevel P s L M B t m φ false z = k')| ≤
      tiltRadius (toRealVec k' - toRealVec k) * C * saddleWeight P s L M B t m φ y k
/-- These estimates hold at every admissible saddle point. -/
def WindowLaw (K : Set (κ → ℝ)) (E d C : ℝ) := ∀ k y, y ∈ K → Saddle P φ t k y → FirstLevel G t m φ y k E d C
/-- Probability of a level. -/
def onLevel (b : Bool) (k : κ → ℤ) := prob G.coupled (fun z ↦ planLevel P s L M B t m φ b z = k)
/-- Probability of hitting S in the arithmetic sample. -/
def inLevels (S : Finset (κ → ℤ)) := prob G.coupled (fun z ↦ planLevel P s L M B t m φ true z ∈ S)
end
/-- Saddle points in K at every level of S. -/ def AllSaddles (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (t : ℝ) (K : Set (κ → ℝ)) (S : Finset (κ → ℤ)) (v : (κ → ℤ) → κ → ℝ) := ∀ k ∈ S, v k ∈ K ∧ Saddle P φ t k (v k)
/-- Weight at each chosen saddle point. -/ def windowWeight (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (v : (κ → ℤ) → κ → ℝ) :=
  fun k ↦ saddleWeight P s L M B t m φ (v k) k
/-- Relative box loss. -/ def windowLoss (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (C E d t η : ℝ) (lo hi : κ → ℤ) :=
  C / √t + edgePrice κ (columnBudget φ) E d C * (2*sideRate lo hi + 4*Fintype.card κ*(3*(η + C/√t)))
/-- Limiting log transform per unit time. -/ def pressure (P : ∀ i, J i → ℤ[X])
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) := ∑ i, slopes P i * (exp (angle φ y i)-1)
/-- Every rescaled level lies near the drift. -/ def Around (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (t η : ℝ) (A : Finset (κ → ℤ)) := ∀ k ∈ A, ‖t⁻¹ • toRealVec k - realImage φ (slopes P)‖ ≤ η
/-- A controlled local inverse to the gradient. -/ def SaddleControl (P : ∀ i, J i → ℤ[X])
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (K : Set (κ → ℝ)) (U ε : ℝ) (g : (κ → ℝ) → κ → ℝ) :=
  ∀ z, ‖z-realImage φ (slopes P)‖ ≤ ε → velocity P φ (g z) = z ∧ g z ∈ K ∧ ‖g z‖ ≤ U * ‖z-realImage φ (slopes P)‖
/-- Constant for replacing the log transform. -/ def pressureCost (J : I → Type*) [∀ i, Fintype (J i)]
    (c : Constants I) (B A : ℝ) := ∑ i, |rowLogCost (J i) (c.roots i) (rowPrice c B A i)|
/-- Total carrier bound. -/ def carrierCap (c : Constants I) := 2 * ∑ i, |c.carriers i|
/-- Weight using only the limiting log transform. -/
def nominalWeight (P : ∀ i, J i → ℤ[X]) (t : ℝ) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (k : κ → ℤ) :=
  exp (t * pressure P φ y - toRealVec k ⬝ᵥ y) / (√t^Fintype.card κ * normalizer P φ y)
/-- Error constant in the general box estimate. -/
def slackCost (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (B q : ℝ) := pressureCost J c B 0 * (q+q^2)
/-- Loss without extra control of exceptional primes. -/ def gapBill (η t : ℝ) := η + η^2 * log (2+t)
section
variable (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
/-- Relative box estimate with limiting pressure. -/ def Nominal (g : (κ → ℝ) → κ → ℝ)
    (lo hi : κ → ℤ) (price F x : ℝ) :=
  let w := fun k ↦ nominalWeight P t φ (g (t⁻¹ • toRealVec k)) k
  |inLevels G t m φ (latticeBox lo hi) - ∑ k ∈ latticeBox lo hi, w k| ≤
    exp (2*F) * (price + F*x) * ∑ k ∈ latticeBox lo hi, w k
/-- Relative box estimate with the exact transform. -/ def ExactBox (g : (κ → ℝ) → κ → ℝ)
    (lo hi : κ → ℤ) (price : ℝ) :=
  let v := fun k ↦ g (t⁻¹ • toRealVec k)
  let w := windowWeight P s L M B t m φ v
  |inLevels G t m φ (latticeBox lo hi) - ∑ k ∈ latticeBox lo hi, w k| ≤
    price * ∑ k ∈ latticeBox lo hi, w k
/-- Maximum relative displacement. -/ def boxLimit (D U ε : ℝ) := min ε (min 1 (min (1 / (1+U)) (1 / (8*(1+D*U)))))
/-- Exact and nominal box estimates with two possible errors. -/ def Moderate (K : Set (κ → ℝ))
    (c : Constants I) (C E d A : ℝ) :=
  ∀ (g : (κ → ℝ) → κ → ℝ) (U ε : ℝ), 0 ≤ U → 0 < ε → SaddleControl P φ K U ε g →
    ∀ η, 0 ≤ η → η ≤ boxLimit (columnBudget φ) U ε →
    ∀ lo hi, lo ≤ hi → Around P φ t η (latticeBox lo hi) →
      let price := windowLoss φ C E d t (U*η) lo hi
      let F := slackCost J c B (columnBudget φ * U)
      let F' := 2 * pressureCost J c B (max A (carrierCap c)) * (columnBudget φ * U)
      AllSaddles P φ t K (latticeBox lo hi) (fun k ↦ g (t⁻¹ • toRealVec k)) ∧
      ExactBox G t m φ g lo hi price ∧
      (η^2*log (2+t) ≤ 1 → Nominal G t m φ g lo hi price F (gapBill η t)) ∧
      (L^2 ≤ cutAt (exp L) t ∨ Covered P s (observed L t B) A →
        Nominal G t m φ g lo hi price F' η)
end
/-- Level, window and box estimates with the arithmetic marginal identified. -/
structure WindowEstimates (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (K : Set (κ → ℝ))
    (c : Constants I) (C E d A : ℝ) : Prop where
  levels : ∀ k y, y ∈ K → Saddle P φ t k y →
    let w := saddleWeight P s L M B t m φ y k
    √t * |onLevel G t m φ false k - w| ≤ C * w ∧
    onLevel G t m φ true k ≤ C * w ∧
    w ≤ 2 * prob G.coupled (fun z ↦ planLevel P s L M B t m φ true z - k ∈
      shiftBox κ (columnBudget φ*(8*C/d)))
  window : ∀ S v, AllSaddles P φ t K S v →
    let w := windowWeight P s L M B t m φ v
    |inLevels G t m φ S - ∑ k ∈ S, w k| ≤
      C / √t * (∑ k ∈ S, w k) + edgePrice κ (columnBudget φ) E d C * ∑ k ∈ edge S, w k
  boxes : Moderate G t m φ K c C E d A
  translations : WindowLaw G t m φ K E d C
  integer_sample : ∀ Q : (κ → ℤ) → Prop,
    prob G.coupled (fun z ↦ Q (planLevel P s L M B t m φ true z)) =
      (∑ x ∈ cells P s v₀ N L M, if Q (φ (vectors P s L B t m x)) then (1:ℝ) else 0) /
        (cells P s v₀ N L M).card
end
end Blocks
namespace Short
/-- A scalar target stays within A√n of its drift from the initial level. -/
def Follows (k : ℕ → ℤ) (n : ℕ) (m A : ℝ) := ∀ i, i < n → |(k i:ℝ) - k 0 - (i:ℝ)*m| ≤ A * √n
/-- One plus the logarithm. -/ def ell (n : ℕ) := 1 + log n
/-- Iterated logarithmic factor. -/ def secondLog (n : ℕ) := 1 + log (ell n)
/-- Improved error in the short window. -/ def rate (n : ℕ) := √(ell n * secondLog n / √n)
/-- One-coordinate vector. -/ def plain (k : ℤ) : Unit → ℤ := fun _ ↦ k
end Short
namespace Blocks
open Valuations
variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)] [DecidableEq I]
section
variable (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (E : Finset (I → ℕ)) (L B t : ℝ)
variable (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ))
/-- Integer projection. -/ def scalarLevel (x : I → ℕ) := φ (vectors P s L B t m x) ()
/-- Weighted probability of level k. -/ def scalarMean (F : (I → ℕ) → ℂ) (k : ℤ) :=
  sampleMean E (fun x ↦ if scalarLevel P s L B t m φ x = k then F x else 0)
/-- Probability of level k. -/
def scalarMass (k : ℤ) := (∑ x ∈ E, if scalarLevel P s L B t m φ x = k then (1:ℝ) else 0) / E.card
end
section
variable [∀ i, DecidableEq (J i)]
/-- Mean local bound and weighted translation bound. -/ def ShortEstimates (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (E : Finset (I → ℕ)) (L B T : ℝ) (n : ℕ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (k : ℕ → ℤ) (b : ℤ) (U V : ℝ) :=
  (∑ i ∈ range n, |√(T+i)*scalarMass P s E L B (T+i) m φ (k i) -
    normalProfile φ (slopes P) (T+i) (Short.plain (k i))| ≤ U*n*Short.rate n) ∧
  ∀ F : (I → ℕ) → ℂ, (∀ x ∈ E, ‖F x‖ ≤ 1) → ∑ i ∈ range n, √(T+i)*‖scalarMean P s E L B (T+i) m φ F (k i) -
      scalarMean P s E L B (T+i) m φ F (k i+b)‖ ≤ V*n*Short.rate n
end
variable [∀ i, LinearOrder (J i)]
/-- Simultaneous estimates on every admissible translated interval. -/ def ShortBound (P : ∀ i, J i → ℤ[X])
    (H σ B A : ℝ) (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (b : ℤ) (U V : ℝ) :=
  ∀ᶠ L : ℝ in atTop, ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → ∀ (T : ℝ) (n : ℕ), 1 ≤ n → (n:ℝ) ≤ T →
  T+(n-1:ℕ) ≤ M → Covered P s (observed L (T+(n-1:ℕ)) B) A → ∀ k, Short.Follows k n (realImage φ (slopes P) ()) A →
  ∀ m, ShortEstimates P s (cells P s v₀ N L M) L B T n m φ k b U V
end Blocks
/-! ## Passing between the statement structures and the proof library

The experiment, coupling and row records below transport each field, retaining the very
same polynomials, integers, masses and tests. The estimates use the original Lean proofs.
-/

namespace Transport
open Matching Valuations Blocks

variable {α β : Type*} {μ : α → ℝ} {ν : β → ℝ}

private def allocation (R : Allocation μ ν) : PolynomialVisits.Matching.Allocation μ ν :=
  ⟨R.left, R.right, R.flow, ⟨R.lw.pos, R.lw.sum⟩, ⟨R.rw.pos, R.rw.sum⟩, R.pos, R.row, R.col⟩

private def copyAllocation (R : PolynomialVisits.Matching.Allocation μ ν) : Allocation μ ν :=
  ⟨R.left, R.right, R.flow, ⟨R.lw.pos, R.lw.sum⟩, ⟨R.rw.pos, R.rw.sum⟩, R.pos, R.row, R.col⟩

section
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ} {E W : Finset ℕ}
private def matching (R : Matched P s E W) : PolynomialVisits.Valuations.Matched P s E W :=
  ⟨allocation R.plan, R.positive, R.prime, R.full, R.saturates⟩

private def copyMatching (R : PolynomialVisits.Valuations.Matched P s E W) : Matched P s E W :=
  ⟨copyAllocation R.plan, R.positive, R.prime, R.full, R.saturates⟩

private def counts {R : Matched P s E W} (G : WithCounts R) :
    PolynomialVisits.Valuations.WithCounts (matching R) :=
  ⟨fun p ↦ ⟨allocation (G.sites p).plan, (G.sites p).maximal⟩, allocation G.joint, G.full, G.agrees⟩

private def copyCounts {R : PolynomialVisits.Valuations.Matched P s E W}
    (G : PolynomialVisits.Valuations.WithCounts R) : WithCounts (copyMatching R) :=
  ⟨fun p ↦ ⟨copyAllocation (G.sites p).plan, (G.sites p).maximal⟩, copyAllocation G.joint, G.full, G.agrees⟩
end

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ} {N : I → ℕ}
    {L M B H σ : ℝ} {κ : Type w}

omit [Fintype I] [∀ i, Fintype (J i)] in
private theorem family (h : ∀ i, Family (P i)) : ∀ i, PolynomialVisits.Family (P i) :=
  fun i ↦ ⟨(h i).degree, (h i).separable⟩

omit [Fintype I] in
private theorem samples (h : Samples P s v₀ N H σ B L M) :
    PolynomialVisits.Blocks.Samples P s v₀ N H σ B L M :=
  fun i ↦ ⟨(h i).shifts, (h i).coprime, (h i).interval, (h i).bounded,
    (h i).cutoff, (h i).size, (h i).possible⟩

private def coupling (G : Coupling P s v₀ N L M B) :
    PolynomialVisits.Blocks.Coupling P s v₀ N L M B :=
  ⟨fun i ↦ matching (G.plans i), fun i ↦ counts (G.counts i)⟩

private def copyCoupling (G : PolynomialVisits.Blocks.Coupling P s v₀ N L M B) :
    Coupling P s v₀ N L M B :=
  ⟨fun i ↦ copyMatching (G.plans i), fun i ↦ copyCounts (G.counts i)⟩

private def row (z : Row P H σ B κ) : PolynomialVisits.Blocks.Row P H σ B κ :=
  ⟨z.L,z.M,z.T,z.s,z.v₀,z.N,z.mask,z.target,samples z.data,z.horizon⟩

private def constants (c : PolynomialVisits.Blocks.Constants I) : Constants I :=
  ⟨c.roots,c.carriers,c.rates,c.small⟩

end Transport

open Transport
set_option maxHeartbeats 1500000

/-! ## Small-factor parity and large-divisor cancellation -/
namespace Signs
open Valuations Relative ArithmeticFunction
variable {P : ℤ[X]} {J : Set ℕ} {η : ℝ}
/-- Scaled Gaussian local term. -/ def gaussian (b : ℝ) (j k : ℕ) := exp (-(((k:ℝ)-b*j)^2)/(2*b*j)) / √(2*π*b)
/-- Odd parity gives −1. -/ def sign (e : Bool) : ℂ := if e then -1 else 1
/-- Alternating sign. -/ def parity (k : ℕ) := (-1:ℂ)^k
section
variable (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ) (σ : ℕ → ℕ → Bool) (b : ℝ)
/-- Joint weighted probability of the indicated sign and level. -/
def atom (j : ℕ) (ε : Bool) (k : ℕ) := complexMean E (fun x ↦ if σ j x = ε ∧ Z j x = k then W x else 0)
/-- Split according to parity. -/ def splitWeight (ε : Bool) (k : ℕ) (u v : ℂ) := (u + sign ε * parity k * v) / 2
/-- Atom coefficient. -/ def coefficient (ε : Bool) (k : ℕ) := splitWeight ε k (complexMean E W) (complexMean E f)
/-- Poisson error at one atom. -/
def tvError (j : ℕ) (ε : Bool) (k : ℕ) := atom E Z W σ j ε k - coefficient E W f ε k * mass (b*j) k
/-- Scaled Gaussian error. -/
def peakError (j : ℕ) (ε : Bool) (k : ℕ) := (√(j:ℝ):ℂ) * atom E Z W σ j ε k - coefficient E W f ε k * gaussian b j k
/-- Sum of absolute errors. -/ def totalError (j : ℕ) := ∑ ε : Bool, variationNorm (tvError E Z W f σ b j ε)
/-- Largest scaled error. -/ def maxError (j : ℕ) := ⨆ x : Bool × ℕ, ‖peakError E Z W f σ b j x.1 x.2‖
/-- Joint bounds on the variation and the local error. -/
def Both (S : Finset ℕ) (C : ℝ) := (∀ j ∈ S, ∀ ε k, ‖peakError E Z W f σ b j ε k‖ ≤ maxError E Z W f σ b j) ∧
  ∑ j ∈ S, (totalError E Z W f σ b j ^ 2 + maxError E Z W f σ b j ^ 2) / (j:ℝ) ≤ C
/-- Average against the small-factor sign. -/
def signedMean (j : ℕ) (u : ℕ → ℂ) := complexMean E (fun x ↦ W x * sign (σ j x) * u (Z j x))
/-- Exponential test. -/ def phase (θ : ℝ) (k : ℕ) := wave (k*θ)
/-- The integers in (x,2x]. -/ def dyad (x : ℝ) := Ioc ⌊x⌋₊ ⌊2*x⌋₊
/-- Positive indices through log log x. -/ def indices (x : ℝ) := Icc 1 ⌊log (log x)⌋₊
/-- Absolute polynomial value. -/ def sizeValue (P : ℤ[X]) (n : ℕ) := (P.eval (n:ℤ)).natAbs
/-- Count prime factors up to the cutoff with multiplicity. -/
def low (x : ℝ) (j n : ℕ) := ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬cutAt x j < p), n.factorization p
/-- Count prime factors above it with multiplicity. -/
def above (x : ℝ) (j n : ℕ) := ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ cutAt x j < p), n.factorization p
/-- Large factors with multiplicity. -/ def largeCount (P : ℤ[X]) (x : ℝ) (j n : ℕ) := above x j (sizeValue P n)
/-- Odd small count. -/ def smallSign (P : ℤ[X]) (x : ℝ) (j n : ℕ) : Bool := decide (¬Even (low x j (sizeValue P n)))
/-- Multiply by the full Liouville sign. -/ def full (P : ℤ[X]) (W : ℕ → ℂ) (n : ℕ) := W n * liouville (sizeValue P n)
/-- Separable and nonconstant. -/ def Regular (P : ℤ[X]) := 0 < P.natDegree ∧ (P.map (Int.castRingHom ℚ)).Separable
/-- Error for an exponential test. -/ def bandError (j : ℕ) (θ : ℝ) :=
  signedMean E Z W σ j (phase θ) - complexMean E f * Complex.exp (-((b*j:ℝ):ℂ) * (1 + wave θ))
/-- Atom bounds and consequences for arbitrary tests and frequencies. -/ def Profile (S : Finset ℕ) (C : ℝ) :=
  Both E Z W f σ b S C ∧ ∀ j ∈ S, (∀ ε, Summable (tvError E Z W f σ b j ε)) ∧ (∀ u : ℕ → ℂ, (∀ k, ‖u k‖ ≤ 1) →
      ‖signedMean E Z W σ j u - complexMean E f * ∑' k, (mass (b*j) k:ℂ) * (parity k * u k)‖ ≤
        totalError E Z W f σ b j) ∧ (⨆ θ, ‖bandError E Z W f σ b j θ‖) ≤ totalError E Z W f σ b j
end
/-- The polynomial n²+1. -/ def quadratic : ℤ[X] := X^2 + C 1
/-- Exactly j large factors and even small-factor parity. -/
def positiveEvent (x : ℝ) (j n : ℕ) := above x j (n^2+1) = j ∧ Even (low x j (n^2+1))
/-- Relative frequency of this event. -/
def positiveCount (x : ℝ) (j : ℕ) := (((dyad x).filter (positiveEvent x j)).card:ℝ) / (dyad x).card
/-- Critical one-sided bound. -/ def threshold := 1 / (2 * √(2 * π))
/-- Parity subseries term. -/ def harmonicTerm (J : Set ℕ) (r j : ℕ) := if j ∈ J ∧ j % 2 = r then 1/(j:ℝ) else 0
/-- Both parity sums diverge. -/ def BothParities (J : Set ℕ) := ∀ r : ℕ, r < 2 → ¬Summable (harmonicTerm J r)
/-- Upper limit hypothesis along J. -/ def PositiveBound (J : Set ℕ) := limsup (fun j : ℕ ↦ limsup
    (fun x : ℝ ↦ ((√(j:ℝ) * positiveCount x j : ℝ) : EReal)) atTop) (atTop ⊓ 𝓟 J) ≤ (threshold:EReal)
/-- Prime divisors all exceed the cutoff. -/ def rough (x : ℝ) (j d : ℕ) := ∀ p ∈ d.primeFactors, cutAt x j < (p:ℝ)
/-- Rough divisors. -/ def parts (x : ℝ) (j n : ℕ) := n.divisors.filter (rough x j)
/-- Polynomial of the inversion coefficients. -/
def profilePolynomial (d : ℕ) : ℂ[X] := X^(cardFactors d-cardDistinctFactors d)*(X-1)^cardDistinctFactors d
/-- Coefficient at level k. -/ def divisorCoeff (k d : ℕ) := (profilePolynomial d).coeff k
/-- Contribution of divisors beyond x^(1−η). -/
def remainderSum (x η : ℝ) (j k m : ℕ) := ∑ d ∈ (parts x j m).filter (fun d : ℕ ↦ x^(1-η) < d), divisorCoeff k d
/-- Signed average of the large divisors. -/ def remainderMean (P : ℤ[X]) (x η : ℝ) (j k : ℕ) (W : ℕ → ℂ) :=
  complexMean (dyad x) (fun n ↦ W n * sign (smallSign P x j n) * remainderSum x η j k (sizeValue P n))
/-- Proportion with equal counts at n and n+1. -/
def equalCounts (x : ℝ) (j : ℕ) := average (dyad x) fun n ↦ flag (above x j (n^2+1) = above x j ((n+1)^2+1))
/-- Proportion with both counts at the central level. -/ def equalCenters (x : ℝ) (j : ℕ) :=
  average (dyad x) fun n ↦ flag (above x j (n^2+1) = j ∧ above x j ((n+1)^2+1) = j)
/-- The reciprocal sum on J diverges. -/
def Harmonic (J : Set ℕ) := ¬Summable (fun j : ℕ ↦ if j ∈ J then 1/(j:ℝ) else 0)
/-- Cancellation of large divisors at the central level along J. -/
def RemainderBound (P : ℤ[X]) (η : ℝ) (W : ℕ → ℂ) (J : Set ℕ) := limsup (fun j : ℕ ↦ limsup
    (fun x : ℝ ↦ ((√(j:ℝ) * ‖remainderMean P x η j (factorCount P*j) W‖:ℝ) : EReal)) atTop) (atTop ⊓ 𝓟 J) ≤ 0
/-- Opening examples. Square-summed errors at the respective constants 1/(2√π) and 1/(2π). -/
theorem opening : ∃ Q R : ℝ, ∀ᶠ x : ℝ in atTop,
    ∑ j ∈ indices x, 1/√(j:ℝ) * |√(j:ℝ) * equalCounts x j - 1/(2*√π)|^2 ≤ Q ∧
    ∑ j ∈ indices x, 1/(j:ℝ) * |(j:ℝ) * equalCenters x j - 1/(2*π)|^2 ≤ R :=
  PolynomialVisits.Signs.opening
/-- Theorem 11.1. Joint variation and local estimates for every bounded complex weight. -/
theorem small_sign (hP : Regular P) : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ W : ℕ → ℂ, (∀ n ∈ dyad x, ‖W n‖ ≤ 1) →
    Profile (dyad x) (largeCount P x) W (full P W) (smallSign P x) (factorCount P) (indices x) C :=
  PolynomialVisits.Signs.small_sign hP
/-- Corollary 1.4. The one-sided bound would imply Chowla for n²+1. -/
theorem chowla (h : limsup (fun j : ℕ ↦ limsup
    (fun x : ℝ ↦ ((√(j:ℝ) * positiveCount x j : ℝ) : EReal)) atTop) atTop ≤ ((1 / (2 * √(2 * π)):ℝ):EReal)) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (liouville (n^2+1):ℝ)) =o[atTop] (fun x ↦ x) :=
  PolynomialVisits.Signs.chowla h
/-- Corollary 1.4 on a subset with two divergent parity sums. -/
theorem chowla_on (hJ : BothParities J) (h : PositiveBound J) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (liouville (n^2+1):ℝ)) =o[atTop] (fun x ↦ x) :=
  PolynomialVisits.Signs.chowla_on hJ h
/-- Section 11. For the signed large divisors a single divergent reciprocal sum suffices. -/
theorem chowla_divisors_on (hη : 0 < η) (hJ : Harmonic J) (h : RemainderBound quadratic η (fun _ ↦ 1) J) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (liouville (n^2+1):ℝ)) =o[atTop] (fun x ↦ x) :=
  PolynomialVisits.Signs.chowla_divisors_on hη hJ h
/-- Section 11. Sufficient cancellation on the large divisors would imply Chowla for n²+1. -/
theorem chowla_divisors (hη : 0 < η) (h : limsup (fun j : ℕ ↦ limsup
      (fun x : ℝ ↦ ((√(j:ℝ) * ‖remainderMean quadratic x η j j (fun _ ↦ 1)‖:ℝ) : EReal)) atTop) atTop ≤ 0) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (liouville (n^2+1):ℝ)) =o[atTop] (fun x ↦ x) :=
  PolynomialVisits.Signs.chowla_divisors hη h
end Signs
/-! ## Uniform laws and convergence theorems -/
namespace Blocks
open Matching Valuations Occupation
variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
variable {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ} {N : I → ℕ}
variable {m : ∀ i, J i → Bool} {L M B H σ α A : ℝ} {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
attribute [local instance] mass_borel mass_countable
variable [DecidableEq I]
/-- Theorem 1.1. Bounded total entropy relative to the product with the actual means. -/
theorem entropy [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (A : ℝ) :
    ∃ Q T : ℝ, ∀ᶠ L : ℝ in atTop, ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
      ∀ {n : ℕ} {α : ℝ} {S : Finset ℕ}, grid S n M α → admissible P s S A L α →
      ∀ m : ∀ i, J i → Bool, EntropyOn (rawLaw P s v₀ N L M B α m)
        (fun j ↦ poissonWeight (means P s v₀ N L M B α m j)) S Q := by
  obtain ⟨Q, T, h⟩ := PolynomialVisits.Blocks.entropy (family hP) hH hσ hB A
  refine ⟨Q, T, h.mono ?_⟩
  intro L hL s v₀ N M H₀
  exact @hL s v₀ N M (samples H₀)
section
variable [∀ i, DecidableEq (J i)] {p₀ : ℕ} [Nonempty I]
/-- Proposition 3.1. One coupling works for every time, including tilted atom bounds. -/
theorem one_coupling [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ d W T U : ℝ, 0 < d ∧ ∀ (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)), Function.Surjective φ →
      ∀ m : ∀ i, J i → Bool, ∀ K : Set (κ → ℝ), IsCompact K → ∀ p₀ : ℕ, p₀.Prime →
      (∀ y ∈ K, lambdaPlus (joinBlocks m) (angle φ y) < log p₀) → ∀ D₀ : ℝ, 0 ≤ D₀ →
      ∃ V C : ℝ, 32 ≤ V ∧ 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
        Nonempty (Coupling P s v₀ N L M B) ∧ ∀ G : Coupling P s v₀ N L M B, HasSum G.coupled 1 ∧
          (∀ x : ℝ, 0 ≤ x → x ≤ M^2 → prob G.coupled (fun z ↦ x ≤ totalD P s L M B z) ≤ W * Relative.loss (4*d) x) ∧
          (∀ t, U ≤ t → t ≤ M → prob G.coupled (fun z ↦ ∃ i, changed P s L M B t i (z i)) ≤
            Fintype.card I * 45 * exp (-(σ/2000 * t^2 * log (2+t)))) ∧ (∀ t, V ≤ t → t ≤ M → InRange p₀ L t →
            ∀ y ∈ K, LocalTilt G t m φ y C D₀ d) := by
  obtain ⟨d, W, T, U, hd, h⟩ := PolynomialVisits.Blocks.one_coupling (κ := κ) (family hP) hH hσ hB
  refine ⟨d, W, T, U, hd, ?_⟩
  intro φ hφ m K hK p₀ hp ht D₀ hD
  obtain ⟨V, C, hV, hC, h₀⟩ := h φ hφ m K hK p₀ hp ht D₀ hD
  refine ⟨V, C, hV, hC, h₀.mono ?_⟩
  intro L hL s v₀ N M H₀ hM
  obtain ⟨⟨G⟩, hG⟩ := hL (samples H₀) hM
  exact ⟨⟨copyCoupling G⟩, fun D ↦ hG (coupling D)⟩
/-- Proposition 4.2. Log transform and tilted bounds on the enlarged domain. -/
theorem exponential_laws [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (hφ : Function.Surjective φ)
    {K : Set (κ → ℝ)} (hK : IsCompact K) {p₀ : ℕ} (hp : p₀.Prime) (hd : ∀ y ∈ K, Domain σ B p₀ m (angle φ y)) :
    ∃ T V C d : ℝ, 32 ≤ V ∧ 0 < C ∧ 0 < d ∧ ∀ᶠ L : ℝ in atTop, ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
        Nonempty (Coupling P s v₀ N L M B) ∧ ∀ G : Coupling P s v₀ N L M B, ∀ t, V ≤ t → t ≤ M → InRange p₀ L t →
          ∀ y ∈ K, ExponentialLaw G t m φ y C d := by
  obtain ⟨T, V, C, d, hV, hC, hd₀, h⟩ :=
    PolynomialVisits.Blocks.exponential_laws (m := m) (family hP) hH hσ hB hφ hK hp hd
  refine ⟨T, V, C, d, hV, hC, hd₀, h.mono ?_⟩
  intro L hL s v₀ N M H₀ hM
  obtain ⟨⟨G⟩, hG⟩ := hL (samples H₀) hM
  exact ⟨⟨copyCoupling G⟩, fun D ↦ hG (coupling D)⟩
/-- Proposition 4.2. Uniform atom bound on the entire lattice. -/
theorem gaussian_tail [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (hφ : Function.Surjective φ) :
    ∃ T V C d : ℝ, 32 ≤ V ∧ 0 < C ∧ 0 < d ∧ ∀ᶠ L : ℝ in atTop, ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
        Nonempty (Coupling P s v₀ N L M B) ∧ ∀ G : Coupling P s v₀ N L M B, ∀ t, V ≤ t → t ≤ M →
          GaussianBound G t m φ C d := by
  obtain ⟨T, V, C, d, hV, hC, hd₀, h⟩ :=
    PolynomialVisits.Blocks.gaussian_tail (m := m) (family hP) hH hσ hB hφ
  refine ⟨T, V, C, d, hV, hC, hd₀, h.mono ?_⟩
  intro L hL s v₀ N M H₀ hM
  obtain ⟨⟨G⟩, hG⟩ := hL (samples H₀) hM
  exact ⟨⟨copyCoupling G⟩, fun D ↦ hG (coupling D)⟩
variable [DecidableEq κ] {K : Set (κ → ℝ)}
/-- Theorem 4.1. Uniform saddle estimates and two errors for moderate deviations. -/
theorem windows [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H)
    (hσ : 0 < σ) (hB : 1 ≤ B) (hφ : Function.Surjective φ) (hK : IsCompact K)
    (hp₀ : p₀.Prime) (hreg : ∀ y ∈ K, lambdaPlus (joinBlocks m) (angle φ y) < log p₀) (A : ℝ) :
    (∀ y, (curvature P φ y).PosDef) ∧ Function.Injective (velocity P φ) ∧
    (K ∈ 𝓝 0 → ∃ (g : (κ → ℝ) → κ → ℝ) (U ε : ℝ), 0 ≤ U ∧ 0 < ε ∧ SaddleControl P φ K U ε g) ∧
    ∃ (c : Constants I) (T T₀ C E d : ℝ), 32 ≤ T ∧ 0 ≤ C ∧ 0 ≤ E ∧ 0 < d ∧
      ∀ᶠ L : ℝ in atTop, ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T₀ ≤ M → Nonempty (Coupling P s v₀ N L M B) ∧
        ∀ G : Coupling P s v₀ N L M B, HasSum G.coupled 1 ∧
          ∀ t, T ≤ t → t ≤ M → InRange p₀ L t → WindowEstimates G t m φ K c C E d A := by
  obtain ⟨hp, hi, hg, c, T, T₀, C, E, d, hT, hC, hE, hd, h⟩ :=
    PolynomialVisits.Blocks.windows (m := m) (family hP) hH hσ hB hφ hK hp₀ hreg A
  refine ⟨hp, hi, hg, constants c, T, T₀, C, E, d, hT, hC, hE, hd, h.mono ?_⟩
  intro L hL s v₀ N M H₀ hM
  obtain ⟨⟨G⟩, hG⟩ := hL (samples H₀) hM
  refine ⟨⟨copyCoupling G⟩, fun D ↦ ⟨(hG (coupling D)).1, ?_⟩⟩
  intro t ht ht' hr
  have hw := (hG (coupling D)).2 t ht ht' hr
  refine ⟨hw.levels, hw.window, hw.boxes, ?_, hw.integer_sample⟩
  intro k y hy hs
  obtain ⟨H, H'⟩ := hw.translations k y hy hs
  exact ⟨⟨H.wt, H.size, H.drift, H.time, H.rate, H.local_error, H.upper, H.tight, H.shift, H.late⟩, H'⟩
end
variable [∀ i, LinearOrder (J i)]
section
variable (hφ : Function.Surjective φ)
include hφ in
/-- Theorem 7.2. Projected variation and square estimates for both differences. -/
theorem stein_law (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (A : ℝ) :
    ∃ Q R T : ℝ, ∀ᶠ L : ℝ in atTop, ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
      ∀ {n : ℕ} {α : ℝ} {S : Finset ℕ}, grid S n M α → admissible P s S A L α →
      ∀ m : ∀ i, J i → Bool, SteinOn P s (cells P s v₀ N L M) L B α m φ S Q R := by
  obtain ⟨Q, R, T, h⟩ := PolynomialVisits.Blocks.stein_law hφ (family hP) hH hσ hB A
  refine ⟨Q, R, T, h.mono ?_⟩
  intro L hL s v₀ N M H₀
  exact @hL s v₀ N M (samples H₀)
end
section
variable [Nonempty I] {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}
/-- Proposition 8.1. Short-window bounds with the smaller iterated logarithmic factor. -/
theorem short_windows (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ)
    (hB : 1 ≤ B) (hφ : Function.Surjective φ₁) (ha : 0 ≤ A) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ b : ℤ, ∃ V : ℝ, 0 ≤ V ∧ ShortBound P H σ B A φ₁ b U V := by
  obtain ⟨U, hU, h⟩ := PolynomialVisits.Blocks.short_windows (family hP) hH hσ hB hφ ha
  refine ⟨U, hU, fun b ↦ ?_⟩
  obtain ⟨V, hV, hL⟩ := h b
  refine ⟨V, hV, hL.mono ?_⟩
  intro L h s v₀ N M H₀
  exact @h s v₀ N M (samples H₀)
end
variable [DecidableEq κ] {R : ℝ} (hφ : Function.Surjective φ) (hκ : 0 < Fintype.card κ)
variable (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2) [Nonempty I]
include hφ hκ in
/-- Theorem 1.2. Both square bounds hold uniformly, including arbitrary tests on the full sample. -/
theorem local_laws (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) : ∃ Q R T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M → ∀ {n : ℕ} {α : ℝ} {S : Finset ℕ}, grid S n M α →
      ∀ m : ∀ i, J i → Bool, LocalOn P s (cells P s v₀ N L M) L B α m φ S Q R := by
  obtain ⟨Q, R, T, h⟩ := PolynomialVisits.Blocks.local_laws hφ hκ (family hP) hH hσ hB
  refine ⟨Q, R, T, h.mono ?_⟩
  intro L hL s v₀ N M H₀
  exact @hL s v₀ N M (samples H₀)
include hφ hd in
/-- Theorem 1.2. Every diverging positive multiplier destroys the weighted bound in dimensions 1 and 2. -/
theorem optimality (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    {v' : ℕ → ℝ} (hv : ∀ j, 0 < j → 0 < v' j) (hv' : Tendsto v' atTop atTop) (U : ℝ) : ∃ T₀ : ℕ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → ∀ {T : ℕ}, T₀ ≤ T → (T:ℝ) ≤ M → ∀ m : ∀ i, J i → Bool,
      U < ∑ j ∈ Icc 1 T, v' j * visitWeight (Fintype.card κ) j * ‖gapTest P s (cells P s v₀ N L M) L B 0 m φ
          (centralTest P s L B m φ T) j (centralPath P φ j)‖^2 := by
  obtain ⟨T₀, h⟩ := PolynomialVisits.Blocks.optimality hφ hd (family hP) hH hσ hB hv hv' U
  refine ⟨T₀, h.mono ?_⟩
  intro L hL s v₀ N M H₀
  exact @hL s v₀ N M (samples H₀)
section
variable {α' : Type*} {f : Filter α'} {z : α' → Row P H σ B κ}
variable (hL : Tendsto (fun a ↦ (z a).L) f atTop) (hT : Tendsto (fun a ↦ (z a).T) f atTop)
variable (hR : ∀ᶠ a in f, Central (realImage φ (slopes P)) R (z a).target (z a).T)
include hφ hL hT hR in
/-- Theorem 1.3. Folded normal limit on the line. -/
theorem line_limit [f.IsCountablyGenerated] (hd₁ : Fintype.card κ = 1)
    (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) : Tendsto (fun a ↦ (z a).law φ (√((z a).T:ℝ))) f
      (𝓝 (folded √(diffusion φ (slopes P)).det)) := by
  exact PolynomialVisits.Blocks.line_limit (z := fun a ↦ row (z a))
    hφ hL hT hR hd₁ (family hP) hH hσ hB
include hφ hL hT hR in
/-- Theorem 1.3. Exponential limit in the plane. -/
theorem plane_limit [f.IsCountablyGenerated] (hd₂ : Fintype.card κ = 2)
    (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun a ↦ (z a).law φ (Occupation.center (diffusion φ (slopes P)) * log ((z a).T:ℝ))) f (𝓝 expLaw) := by
  exact PolynomialVisits.Blocks.plane_limit (z := fun a ↦ row (z a))
    hφ hL hT hR hd₂ (family hP) hH hσ hB
include hφ hL hT hR in
/-- Theorem 1.3. All moments on the line. -/
theorem line_moments (hd₁ : Fintype.card κ = 1) (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (q : ℕ) :
    Tendsto (fun a ↦ power ((z a).law φ (√((z a).T:ℝ))) q) f
      (𝓝 (power (folded √(diffusion φ (slopes P)).det) q)) := by
  exact PolynomialVisits.Blocks.line_moments (z := fun a ↦ row (z a))
    hφ hL hT hR hd₁ (family hP) hH hσ hB q
include hφ hL hT hR in
/-- Theorem 1.3. All moments in the plane. -/
theorem plane_moments (hd₂ : Fintype.card κ = 2) (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (q : ℕ) :
    Tendsto (fun a ↦ power ((z a).law φ (Occupation.center (diffusion φ (slopes P)) * log ((z a).T:ℝ))) q)
      f (𝓝 (power expLaw q)) := by
  exact PolynomialVisits.Blocks.plane_moments (z := fun a ↦ row (z a))
    hφ hL hT hR hd₂ (family hP) hH hσ hB q
section
variable {E : Finset ℝ} {p : ℝ → κ → ℝ} (hd₂ : Fintype.card κ = 2) (hE : Powers E)
variable (hc : ∀ᶠ u in f, Follows E (realImage φ (slopes P)) p R (z u).target (z u).T)
include hφ hd₂ hE hL hT hc in
/-- Theorem 1.3. Gamma limit along a displaced planar curve. -/
theorem gamma_limit [f.IsCountablyGenerated] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun u ↦ (z u).law φ ((z u).normalizer φ)) f
      (𝓝 (gammaLaw (Occupation.rho (diffusion φ (slopes P)) (p (1/2))) (Occupation.rho_pos ..))) := by
  exact PolynomialVisits.Blocks.gamma_limit (z := fun a ↦ row (z a))
    (E := E) (p := p) hφ hL hT hd₂ ⟨hE.half,hE.range⟩ hc (family hP) hH hσ hB
include hφ hd₂ hL hT in
/-- Theorem 1.3. Distribution and all moments for a square-root displacement. -/
theorem displaced_limit [f.IsCountablyGenerated] (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (x : κ → ℝ) :
    let Q := gammaLaw (Occupation.rho (diffusion φ (slopes P)) x) (Occupation.rho_pos ..)
    let ν := fun u ↦ ((z u).atCurve φ x).law φ (((z u).atCurve φ x).normalizer φ)
    Tendsto ν f (𝓝 Q) ∧ ∀ q, Tendsto (fun u ↦ power (ν u) q) f (𝓝 (power Q q)) := by
  exact PolynomialVisits.Blocks.displaced_limit (z := fun a ↦ row (z a))
    hφ hL hT hd₂ (family hP) hH hσ hB x
end
end
variable {ι : Type*} [Fintype ι] {E : Finset ℝ} {p : ι → ℝ → κ → ℝ} (hd₂ : Fintype.card κ = 2) (hE : Powers E)
variable {α' : Type*} {f : Filter α'} {z : α' → Row P H σ B κ} {k : α' → ι → ℕ → κ → ℤ}
variable (hL : Tendsto (fun u ↦ (z u).L) f atTop) (hT : Tendsto (fun u ↦ (z u).T) f atTop)
include hφ hd₂ hL hT in
/-- Theorem 1.3. Distinct displacements have independent gamma limits. -/
theorem displaced_joint (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B)
    {x : ι → κ → ℝ} (hx : Function.Injective x) :
    Tendsto (fun u ↦ (z u).vectorLaw φ (fun a ↦ displaced P φ (x a))) f
      (𝓝 (productGamma (fun a ↦ Occupation.rho (diffusion φ (slopes P)) (x a))
        (fun _ ↦ Occupation.rho_pos ..))) := by
  exact PolynomialVisits.Blocks.displaced_joint (z := fun a ↦ row (z a))
    hφ hd₂ hL hT (family hP) hH hσ hB hx
variable (hR : ∀ᶠ u in f, ∀ b, Follows E (realImage φ (slopes P)) (p b) R (k u b) (z u).T)
variable [DecidableEq ι] [f.NeBot]
include hφ hd₂ hE hL hT hR in
/-- Theorem 10.1. Weak convergence, Laplace formula, independence by group and all mixed moments. -/
theorem moving_visits (hP : ∀ i, Family (P i)) (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ Q : ProbabilityMeasure (ι → FiniteMeasure unitInterval), Tendsto (fun u ↦ (z u).measureLaw φ (k u)) f (𝓝 Q) ∧
      HasTransform Q (shapes (diffusion φ (slopes P)) p) (overlap E p) ∧
      iIndepFun (groupView (label p)) (Q : Measure (ι → FiniteMeasure unitInterval)) ∧
      ∀ n : ℕ, ∀ {M' : Fin n → ℝ} {Y : Fin n → ι → ℝ → ℝ}, (∀ i, Probe (Y i) (M' i)) →
        Integrable (fun x ↦ ∏ i, evalProbe (Y i) x) Q ∧
        Tendsto (fun u ↦ ∫ x, ∏ i, evalProbe (Y i) x ∂((z u).measureLaw φ (k u) : Measure (ι → FiniteMeasure unitInterval))) f
          (𝓝 (∫ x, ∏ i, evalProbe (Y i) x ∂(Q : Measure (ι → FiniteMeasure unitInterval)))) := by
  obtain ⟨Q, hQ, hY, hi, hj⟩ :=
    PolynomialVisits.Blocks.moving_visits (z := fun a ↦ row (z a)) (p := p) (E := E) (k := k)
      hφ hd₂ ⟨hE.half,hE.range⟩ hL hT hR (family hP) hH hσ hB
  refine ⟨Q, hQ, ?_, hi, ?_⟩
  · intro h H hh
    exact hY (h := h) (H := H) ⟨hh.size, hh.measurable, hh.range, hh.continuous⟩
  · intro n M' Y hY'
    exact hj n (M' := M') (Y := Y) fun i ↦
      ⟨(hY' i).size, (hY' i).measurable, (hY' i).range, (hY' i).continuous⟩
end Blocks
end Visits
end
end
