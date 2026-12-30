import CyclePilotReflectionAxis

/-! Complete two-axis harmonic reflection labels. No graph-specific
relation hypotheses or search over phases occur in the construction. -/
noncomputable section
namespace CyclePilotTwoPrime
open Finset CyclePilotTriangular

/-- Over three finite fields, the two input axes have a harmonic
reflection-injective label in the product of the smaller axis
and a top field with enough room for the reflection pairs. -/
theorem exists_label {K Q F : Type*} [Field K] [Field Q] [Field F]
    [Fintype K] [Fintype Q] [Fintype F]
    (hkchar : ringChar K ≠ 2) (hqchar : ringChar Q ≠ 2)
    (hkc : 5 ≤ Fintype.card K) (hqc : 5 ≤ Fintype.card Q)
    (hcard : (Fintype.card Q + 1)/2 ≤ Fintype.card F)
    (hunit : (Fintype.card Q : F) ≠ 0)
    (hscale : (Fintype.card K : F) ≠ 1) :
    ∃ L : K → Q → K × F,
      (∀ a b x y, L a x = L b y ↔ (a=b ∧ x=y) ∨ (a= -b ∧ x= -y)) ∧
      (∀ x, ∑ a, L a x = 0) ∧ (∀ a, ∑ x, L a x = 0) := by
  classical
  obtain ⟨g,hgs,hg⟩ := CyclePilotReflectionAxis.exists_top (Q := Q) (F := F) hqchar hcard hunit
  obtain ⟨c,hc0,hc1,hcn⟩ := CyclePilotNonsquare.chooseC (K := K) hkchar hkc
  have hc1' : c ≠ 1 := by
    intro he
    subst c
    exact hcn IsSquare.one
  obtain ⟨A,hA0,hAs,hA⟩ := CyclePilotReflectionAxis.exists_mask
    (Q := Q) (F := K) hqchar hqc c hc0 hc1'
  let s := fun (a : K) (u : F) => scaleCoeff a * u
  have hs (a : K) : Function.Injective (s a) := fun _ _ h =>
    mul_left_cancel₀ (scaleCoeff_nonzero hscale a) h
  have hf (a b : K) (h : a=0 ↔ b=0) : s a = s b := by
    funext u
    by_cases ha : a=0
    · simp [s,scaleCoeff,ha,h.mp ha]
    · have hb : b ≠ 0 := fun hb => ha (h.mpr hb)
      simp [s,scaleCoeff,ha,hb]
  obtain ⟨P,hPs,_,hP⟩ := exists_step hkchar hkc A (fun x : Q => -x) 0
    (fun x => neg_neg x) (neg_zero) hA0 hA g hg s hs hf
  let L := fun a x => (lower P A (fun x : Q => -x) a x, s a (g x))
  have hAr : ∑ x, A (-x) = 0 := by
    calc
      _ = ∑ x, A x := Equiv.sum_comp (Equiv.neg Q) A
      _ = 0 := hAs
  refine ⟨L,hP,?_,?_⟩
  · intro x
    apply Prod.ext
    · change AddMonoidHom.fst K F (∑ a, L a x) = 0
      rw [map_sum]
      simpa [L] using lower_harmonic_low P A (fun x : Q => -x) hPs x
    · change AddMonoidHom.snd K F (∑ a, L a x) = 0
      rw [map_sum]
      simpa [L,s] using (scaled_harmonic g id hgs (0 : K) x).1
  · intro a
    apply Prod.ext
    · change AddMonoidHom.fst K F (∑ x, L a x) = 0
      rw [map_sum]
      simpa [L] using lower_harmonic_upper P A (fun x : Q => -x) id hAs hAr a
    · change AddMonoidHom.snd K F (∑ x, L a x) = 0
      rw [map_sum]
      simpa [L,s] using (scaled_harmonic g id hgs a (0 : Q)).2

/- Prime-field cardinality and Bertrand close the input existence. -/


#print axioms exists_label
/-- Prime-field specialization, with only the numerical top-prime
inequalities as premises. -/
theorem prime_given (p q m : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact m.Prime]
    (hp5 : 5 ≤ p) (hpq : p < q) (hpm : p ≤ m) (hmq : m < q)
    (hm : (q+1)/2 ≤ m) :
    ∃ L : ZMod p → ZMod q → ZMod p × ZMod m,
      (∀ a b x y, L a x = L b y ↔ (a=b ∧ x=y) ∨ (a= -b ∧ x= -y)) ∧
      (∀ x, ∑ a, L a x = 0) ∧ (∀ a, ∑ x, L a x = 0) := by
  have hpchar : ringChar (ZMod p) ≠ 2 := by
    rw [ringChar.eq (ZMod p) p]
    omega
  have hqchar : ringChar (ZMod q) ≠ 2 := by
    rw [ringChar.eq (ZMod q) q]
    omega
  have hunit : (q : ZMod m) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff q m).mp h
    rcases (Nat.dvd_prime (Fact.out : q.Prime)).1 hd with he|he <;> omega
  have hscale : (p : ZMod m) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
    rcases lt_or_eq_of_le hpm with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · rw [heq,Nat.mod_self] at hv
      omega
  have hqc : 5 ≤ q := by omega
  exact exists_label hpchar hqchar (by simpa using hp5) (by simpa using hqc)
    (by simpa using hm) (by simpa using hunit) (by simpa using hscale)

#print axioms prime_given

end CyclePilotTwoPrime
