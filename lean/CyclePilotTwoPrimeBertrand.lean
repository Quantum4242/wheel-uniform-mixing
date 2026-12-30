import CyclePilotTwoPrime
import Mathlib.NumberTheory.Bertrand

/-! The prime-gap premise in the two-axis theorem is eliminated
by Mathlib's proof of Bertrand's postulate. -/
noncomputable section
namespace CyclePilotTwoPrime
open Finset

theorem choose_top_prime (p q : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) :
    ∃ m, m.Prime ∧ p ≤ m ∧ m < q ∧ (q+1)/2 ≤ m := by
  obtain ⟨m0,hm0,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul ((q-1)/2) (by omega)
  by_cases h : p ≤ m0
  · exact ⟨m0,hm0,h,by omega,by omega⟩
  · exact ⟨p,hp,le_rfl,hpq,by omega⟩

/-- Complete two-prime squarefree label construction with a strictly
smaller finite abelian label group. No prime gap or label premises. -/
theorem prime_pair_label (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp5 : 5 ≤ p) (hpq : p < q) :
    ∃ m : ℕ, ∃ hm : m.Prime, letI : Fact m.Prime := ⟨hm⟩
      m < q ∧ Fintype.card (ZMod p × ZMod m) < p*q ∧
      ∃ L : ZMod p → ZMod q → ZMod p × ZMod m,
        (∀ a b x y, L a x = L b y ↔ (a=b ∧ x=y) ∨ (a= -b ∧ x= -y)) ∧
        (∀ x, ∑ a, L a x = 0) ∧ (∀ a, ∑ x, L a x = 0) := by
  obtain ⟨m,hm,hpm,hmq,hcard⟩ := choose_top_prime p q Fact.out hp5 hpq
  letI : Fact m.Prime := ⟨hm⟩
  refine ⟨m,hm,hmq,?_,prime_given p q m hp5 hpq hpm hmq hcard⟩
  simpa using Nat.mul_lt_mul_of_pos_left hmq (by omega : 0 < p)

#print axioms choose_top_prime
#print axioms prime_pair_label
end CyclePilotTwoPrime
