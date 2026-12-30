import CyclePilotCyclotomicFilter
import CyclePilotProductCharacters
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Actual finite-vector auxiliary labels in characteristic q.
A coordinate representation of a cyclotomic finite-field vector space
supplies a finite q-torsion character family, with no norm bound. -/
noncomputable section
namespace CyclePilotFiniteScalarFilter
open Finset CyclePilotCyclotomicFilter CyclePilotPrimeIntroCRT
variable {m q : ℕ} [NeZero m] [Fact q.Prime]

theorem finite_vector_filter (hm : Odd m) (hq : q≠2) (hdiv : ¬q∣m) :
    ∃ n : ℕ, ∃ C : ZMod m→Fin n→ZMod q,
      (∀ k,Harmonic (fun i=>C i k)) ∧
      (∀ i j, C i=C j ↔ i=j ∨ i= -j) ∧
      (∀ i j,C i+C j≠0) := by
  classical
  letI : NeZero (m : ZMod q) := ⟨fun h=>hdiv ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  let K := CyclotomicField m (ZMod q)
  letI : Module.Finite (ZMod q) K := IsCyclotomicExtension.finite_of_singleton m (ZMod q) K
  obtain ⟨ζ,hζ⟩ : ∃ ζ : K, IsPrimitiveRoot ζ m :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S:={m}) (ZMod q) K (by simp) (NeZero.ne m)
  have h2 : (2:K)≠0 := by
    intro h
    have he' : algebraMap (ZMod q) K (2:ZMod q)=algebraMap (ZMod q) K 0 := by
      rw [map_ofNat,map_zero]
      exact h
    have he : (2:ZMod q)=0 := (algebraMap (ZMod q) K).injective he'
    have hd : q∣2 := (ZMod.natCast_eq_zero_iff _ _).mp he
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with he|he
    · exact (Fact.out : q.Prime).ne_one he
    · exact hq he
  let b := Module.finBasis (ZMod q) K
  let C : ZMod m→Fin (Module.finrank (ZMod q) K)→ZMod q := fun i k=>b.repr (label hζ i) k
  refine ⟨_,C,?_,?_,?_⟩
  · intro k r hr hd i
    let L : K→ₗ[ZMod q] ZMod q := b.coord k
    change (∑ l : Fin r,L (label hζ (i+(l:ℕ) • ((m/r:ℕ):ZMod m))))=0
    rw [← map_sum,label_harmonic hζ r hr hd i,map_zero]
  · intro i j
    rw [← label_eq_iff hζ i j]
    constructor
    · intro he
      apply b.repr.injective
      ext k
      exact congrFun he k
    · intro he
      funext k
      exact congrArg (fun a:K=>b.repr a k) he
  · intro i j he
    apply label_opposite hζ hm h2 i j
    apply b.repr.injective
    ext k
    rw [map_add,Finsupp.add_apply,map_zero,Finsupp.zero_apply]
    exact congrFun he k

#print axioms finite_vector_filter
end CyclePilotFiniteScalarFilter
