import CyclePilotProjectionFourier
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

open scoped BigOperators
noncomputable section
namespace CyclePilotProjection
open AddChar Polynomial
variable {N : ℕ} [NeZero N]

theorem chi_one_pow (j : ℕ) :
    chi (1 : ZMod N)^j = chi (j : ZMod N) := by
  rw [← map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

theorem chi_one_primitive : IsPrimitiveRoot (chi (1 : ZMod N)) N := by
  constructor
  · rw [chi_one_pow]
    simp
  · intro j hj
    rw [chi_one_pow, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at hj
    have hz := ZMod.injective_stdAddChar hj
    exact (ZMod.natCast_eq_zero_iff j N).mp hz

def rationalWord (v : ZMod N → ℤ) : ℚ[X] :=
  ∑ j, C (v j : ℚ) * X^j.val

theorem rationalWord_eval (v : ZMod N → ℤ) (k : ZMod N) :
    aeval (chi k) (rationalWord v) = fourier v k := by
  unfold rationalWord fourier
  simp only [map_sum, map_mul, aeval_C, aeval_X, map_pow]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  rw [← map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- Minpoly transport of a true integer full-root relation to every
primitive frequency of the cyclic Fourier transform. -/
theorem fourier_zero_coprime (v : ZMod N → ℤ)
    (hv : fourier v 1 = 0) (k : ZMod N) (hk : k.val.Coprime N) :
    fourier v k = 0 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hp : IsPrimitiveRoot (chi k) N := by
    rw [← ZMod.natCast_zmod_val k, ← chi_one_pow]
    exact chi_one_primitive.pow_of_coprime k.val hk
  have h1 : aeval (chi (1 : ZMod N)) (rationalWord v) = 0 := by
    rwa [rationalWord_eval]
  have hd := minpoly.dvd ℚ (chi (1 : ZMod N)) h1
  rw [← cyclotomic_eq_minpoly_rat chi_one_primitive hN,
    cyclotomic_eq_minpoly_rat hp hN] at hd
  obtain ⟨q,hq⟩ := hd
  rw [← rationalWord_eval, hq, map_mul, minpoly.aeval, zero_mul]

theorem chi_prime_fibre_phase (k : ZMod N) {r : ℕ} (hr : r ∣ N)
    (hrk : r ∣ k.val) : chi (k*((N/r:ℕ):ZMod N)) = 1 := by
  have he : N ∣ k.val*(N/r) := by
    obtain ⟨a,ha⟩ := hrk
    refine ⟨a, ?_⟩
    rw [ha]
    calc
      r*a*(N/r) = (N/r*r)*a := by ring
      _ = N*a := by rw [Nat.div_mul_cancel hr]
  have hz : k*((N/r:ℕ):ZMod N) = 0 := by
    rw [← ZMod.natCast_zmod_val k, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).2 he
  rw [hz]
  exact (ZMod.stdAddChar (N := N)).map_zero_eq_one

/-- The exact prime-excluded invariance for an actual cyclic root relation.
The list only needs to contain the standard shift of each other prime divisor. -/
theorem prime_excluded_invariance (v : ZMod N → ℤ)
    (hv : fourier v 1 = 0) (p : ℕ)
    (ps : List (ℕ × ZMod N))
    (hcover : ∀ r : ℕ, Nat.Prime r → r ∣ N → r ≠ p →
      (r,((N/r:ℕ):ZMod N)) ∈ ps) :
    shift ((N/p:ℕ):ZMod N) (projection ps v) = projection ps v := by
  apply projection_invariant_of_frequency_cover
  intro k
  by_cases hk : k.val.Coprime N
  · exact Or.inl (fourier_zero_coprime v hv k hk)
  · have hg : Nat.gcd k.val N ≠ 1 := hk
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hg
    have hrN := dvd_trans hd (Nat.gcd_dvd_right k.val N)
    have hrK := dvd_trans hd (Nat.gcd_dvd_left k.val N)
    have hphase := chi_prime_fibre_phase k hrN hrK
    by_cases h : r = p
    · subst r
      exact Or.inr (Or.inl hphase)
    · exact Or.inr (Or.inr ⟨(r,((N/r:ℕ):ZMod N)),hcover r hr hrN h,hphase⟩)

#print axioms chi_one_pow
#print axioms chi_one_primitive
#print axioms rationalWord_eval
#print axioms fourier_zero_coprime
#print axioms chi_prime_fibre_phase
#print axioms prime_excluded_invariance
end CyclePilotProjection

