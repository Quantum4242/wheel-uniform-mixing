import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-!
# Cycle spectral relation core (independent relation proof core)

Independent module for the cycle quantum-walk uniform mixing core.
Proof route: Mathlib finite involution cancellation; primitive-root power
independence and the finite span cardinality criterion.
No finite-dimensional instance on the ambient complex numbers over rationals.
-/

open scoped BigOperators
open Module Submodule Polynomial

namespace CyclePilotRelation

/-- Signed involution cancellation in any additive abelian group, even with
2-torsion. Negative fixed points must have zero label. -/
theorem signed_involution_relation_sum_zero
    {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (σ : ι → ι) (s D : ι → ℤ) (f : ι → A)
    (hσ : Function.Involutive σ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hf : ∀ i, f (σ i) = s i • f i)
    (hD : ∀ i, D i + s i * D (σ i) = 0)
    (hneg : ∀ i, σ i = i → s i = -1 → f i = 0) :
    ∑ i, D i • f i = 0 := by
  classical
  refine Finset.sum_ninvolution (s := Finset.univ)
    (f := fun i => D i • f i) σ ?_ ?_ ?_ ?_
  · intro i
    calc
      D i • f i + D (σ i) • f (σ i) =
          (D i + s i * D (σ i)) • f i := by
        rw [hf i, smul_smul, mul_comm (D (σ i)) (s i), add_smul]
      _ = 0 := by rw [hD i, zero_smul]
  · intro i hi hfix
    apply hi
    rcases hs i with hpos | hminus
    · have hd : D i + D i = 0 := by
        simpa [hfix, hpos] using hD i
      have hdi : D i = 0 := add_self_eq_zero.mp hd
      simp [hdi]
    · rw [hneg i hfix hminus, smul_zero]
  · intro i
    exact Finset.mem_univ _
  · exact hσ

/-- The first totient-many powers of a primitive root are independent over
the rationals, via the cyclotomic minimal polynomial. -/
theorem primitive_totient_powers_independent
    {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    LinearIndependent ℚ (fun i : Fin n.totient => ζ ^ (i : ℕ)) := by
  have hdeg : (minpoly ℚ ζ).natDegree = n.totient := by
    rw [← cyclotomic_eq_minpoly_rat hζ hn, natDegree_cyclotomic]
  exact (linearIndependent_pow (K := ℚ) ζ).comp
    (Fin.castLEEmb hdeg.ge) (Fin.castLEEmb hdeg.ge).injective

/-- A retained family with cardinality φ(n), spanning the first φ(n)
primitive-root powers, is independent. Only its span is finite. -/
theorem retained_family_independent
    {ι : Type*} [Fintype ι] {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (b : ι → ℂ) (hcard : Fintype.card ι = n.totient)
    (hspan : ∀ i : Fin n.totient,
      ζ ^ (i : ℕ) ∈ Submodule.span ℚ (Set.range b)) :
    LinearIndependent ℚ b := by
  classical
  have hp := primitive_totient_powers_independent hζ hn
  have hs : Submodule.span ℚ (Set.range (fun i : Fin n.totient => ζ ^ (i : ℕ))) ≤
      Submodule.span ℚ (Set.range b) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hspan i
  let : Module.Finite ℚ (Submodule.span ℚ (Set.range b)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range b)
  have hle := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hp, Fintype.card_fin] at hle
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ι ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range b))
  rw [hcard]
  exact hle

/-- An independent rational family admits no nonzero integer coefficient
relation. This connects the coordinate array to exact frequency equality. -/
theorem integer_relation_iff_zero
    {ι : Type*} [Fintype ι] (b : ι → ℂ)
    (hb : LinearIndependent ℚ b) (D : ι → ℤ) :
    (∑ i, (D i : ℚ) • b i) = 0 ↔ ∀ i, D i = 0 := by
  constructor
  · intro hz i
    have hi := Fintype.linearIndependent_iff.mp hb (fun j => (D j : ℚ)) hz i
    exact_mod_cast hi
  · intro hz
    simp [hz]

/-- A root fibre of length p has sum zero. Primality is not necessary for
this local geometric identity. -/
theorem primitive_fiber_sum_zero
    {p q : ℕ} {ζ : ℂ} (hp : 1 < p) (hq : 0 < q)
    (hζ : IsPrimitiveRoot ζ (q * p)) (r : ℕ) :
    ∑ k ∈ Finset.range p, ζ ^ (r + q * k) = 0 := by
  have hprim : IsPrimitiveRoot (ζ ^ q) p :=
    IsPrimitiveRoot.pow (a := q) (b := p) (Nat.mul_pos hq (lt_trans Nat.zero_lt_one hp)) hζ rfl
  calc
    ∑ k ∈ Finset.range p, ζ ^ (r + q * k) =
        ζ ^ r * ∑ k ∈ Finset.range p, (ζ ^ q) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_add, pow_mul]
    _ = 0 := by rw [hprim.geom_sum_eq_zero hp, mul_zero]

#print axioms signed_involution_relation_sum_zero
#print axioms primitive_totient_powers_independent
#print axioms retained_family_independent
#print axioms integer_relation_iff_zero
#print axioms primitive_fiber_sum_zero

end CyclePilotRelation

