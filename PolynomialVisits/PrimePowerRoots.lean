module

public import PolynomialVisits.ResidueRoots

/-! # Uniform root counts by two extra digits, including bad primes -/

namespace PolynomialVisits
open Polynomial Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {P : ℤ[X]} {D p k : ℕ} {a b : ℤ}
variable {s : ℤ} {x y : ℕ}

def rootCode (D p k : ℕ) (s : ℤ) (x : ℕ) :=
  (((x:ℤ)+s : ZMod p), x / p % D, D * x / p^k)

theorem Certificate.code_unique (H : Certificate P D)
    (hx : x ∈ congruenceRoots P s (p^k)) (hy : y ∈ congruenceRoots P s (p^k))
    (h : rootCode D p k s x = rootCode D p k s y) : x = y := by
  obtain ⟨_,ha⟩ := mem_congruenceRoots.mp hx
  obtain ⟨_,hb⟩ := mem_congruenceRoots.mp hy
  rw [Nat.cast_pow] at ha hb
  simp only [rootCode,Prod.mk.injEq,add_left_inj, Int.cast_natCast] at h
  have hc : x ≡ y [MOD D*p] := by
    change x % (D*p) = y % (D*p)
    rw [mul_comm D, Nat.mod_mul, Nat.mod_mul,
      show x % p = y % p from (ZMod.natCast_eq_natCast_iff x y p).mp h.1, h.2.1]
  have hw : (D:ℤ)*p ∣ ((y:ℤ)+s) - ((x:ℤ)+s) := by
    rw [add_sub_add_right_eq_sub, ← Nat.cast_mul]
    exact hc.dvd
  have he := H.separate ha hb hw
  rw [add_sub_add_right_eq_sub, mul_sub, ← Nat.cast_pow, ← Nat.cast_mul,
    ← Nat.cast_mul] at he
  have hm := Nat.modEq_iff_dvd.mpr he
  apply Nat.eq_of_mul_eq_mul_left H.pos
  exact (Nat.mod_add_div (D*x) (p^k)).symm.trans (by
    rw [show (D*x) % p^k = (D*y) % p^k from hm,h.2.2,Nat.mod_add_div])

theorem Certificate.bound_lifts (H : Certificate P D)
    (hp : 0 < p) (hk : 0 < k) (s : ℤ) :
    (congruenceRoots P s (p^k)).card ≤ rho P p * (D * D) := by
  let : NeZero p := ⟨hp.ne'⟩
  let T := residueRoots P p ×ˢ (range D ×ˢ range D)
  have he : T.card = rho P p * (D * D) := by simp [T,rho_eq]
  rw [← he]
  refine card_le_card_of_injOn (rootCode D p k s) ?_ (fun _ hx _ hy ↦
    H.code_unique hx hy)
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_congruenceRoots.mp hx
  have ht := dvd_pow_self p hk.ne'
  have hc : (p:ℤ) ∣ P.eval ((x:ℤ)+s) := (Int.natCast_dvd_natCast.mpr ht).trans h₂
  refine mem_product.mpr ⟨?_,mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ H.pos),
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).mpr
      (Nat.mul_lt_mul_of_pos_left h₁ H.pos))⟩⟩
  simpa [rootCode] using (mem_residueRoots.mpr hc)

theorem uniform_prime_power (hP : P.natDegree ≠ 0)
    (hs : (P.map (Int.castRingHom ℚ)).Separable) :
    ∃ C : ℕ, ∀ {p k : ℕ}, p.Prime → 0 < k → ∀ s : ℤ,
      (congruenceRoots P s (p^k)).card ≤ C := by
  obtain ⟨D,H⟩ := certificate_exists hP hs
  refine ⟨max P.natDegree D * (D * D),fun {p k} hp hk s ↦ ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  exact (H.bound_lifts hp.pos hk s).trans (Nat.mul_le_mul_right _ H.rho_le)

end
end
end PolynomialVisits
