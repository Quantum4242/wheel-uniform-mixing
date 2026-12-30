import Mathlib.FieldTheory.Finite.Basic
import CyclePilotHarmonicMask

/-! The nonsquare pairing ingredient of the odd spectral-label
construction. It works over every finite field of odd order >= 5. -/
noncomputable section
namespace CyclePilotNonsquare
open Finset
variable {K : Type*} [Field K]

theorem noCross (c x y : K) (hc : ¬IsSquare c) (hy : y ≠ 0) :
    x^2 ≠ c * y^2 := by
  intro h
  apply hc
  rw [isSquare_iff_exists_sq]
  refine ⟨x/y, ?_⟩
  rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]

theorem chooseC [Fintype K] (hchar : ringChar K ≠ 2) (hcard : 5 ≤ Fintype.card K) :
    ∃ c : K, c ≠ 0 ∧ c ≠ -1 ∧ ¬IsSquare c := by
  classical
  obtain ⟨c,hc⟩ := FiniteField.exists_nonsquare (F := K) hchar
  have hc0 : c ≠ 0 := fun h => hc (h ▸ IsSquare.zero)
  by_cases hc1 : c = -1
  · have hs : ({0,1,-1} : Finset K).card ≤ 3 := by
      calc
        _ ≤ ({1,-1} : Finset K).card + 1 := card_insert_le _ _
        _ ≤ ({-1} : Finset K).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) _
        _ = 3 := by simp
    have ht : ({0,1,-1} : Finset K).card < (univ : Finset K).card := by
      rw [card_univ]; omega
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card ht
    simp only [mem_insert, mem_singleton, not_or] at hb
    have hb2 : b^2 ≠ 1 := by
      intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show b^2 = (1:K)^2 by simpa using h) with h1|h1
      · exact hb.2.1 h1
      · exact hb.2.2 h1
    refine ⟨c*b^2,mul_ne_zero hc0 (pow_ne_zero _ hb.1),?_,?_⟩
    · rw [hc1, neg_mul, one_mul]
      exact fun h => hb2 (neg_injective h)
    · rw [isSquare_iff_exists_sq]
      rintro ⟨x,hx⟩
      exact noCross c x b hc hb.1 hx.symm
  · exact ⟨c,hc0,hc1,hc⟩

/-- Half-orientation, selected by any ordering of the finite field. -/
theorem chooseHalf [Fintype K] (hchar : ringChar K ≠ 2) :
    ∃ H : K → Prop, ∀ x, x ≠ 0 → (H (-x) ↔ ¬H x) := by
  classical
  let e := Fintype.equivFin K
  refine ⟨fun x => e x < e (-x), ?_⟩
  intro x hx
  have ht : (2:K) ≠ 0 := by
    intro h
    have hd : ringChar K ∣ 2 := ringChar.dvd (x := 2) (by simpa using h)
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1|h2
    · exact CharP.char_ne_one K (ringChar K) h1
    · exact hchar h2
  have hne : x ≠ -x := by
    intro he
    have hz : (2:K)*x=0 := by
      rw [two_mul]
      calc
        x+x = -x+x := congrArg (fun z => z+x) he
        _ = 0 := neg_add_cancel x
    exact (mul_ne_zero ht hx) hz
  have hne' : e x ≠ e (-x) := fun h => hne (e.injective h)
  simp only [neg_neg]
  exact ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne')⟩

/-- The paired-square permutation, with 0 fixed. -/
def P (c : K) (H : K → Prop) (x : K) : K := by
  classical
  exact if H x then x^2 else c*x^2

theorem Pzero (c : K) (H : K → Prop) : P c H 0 = 0 := by
  classical
  simp [P]

theorem Ppair (c : K) (H : K → Prop)
    (hH : ∀ x, x ≠ 0 → (H (-x) ↔ ¬H x)) (x : K) :
    P c H x + P c H (-x) = (1+c)*x^2 := by
  classical
  by_cases hx : x = 0
  · simp [hx, Pzero]
  · by_cases h : H x
    · have hn : ¬H (-x) := fun hh => (hH x hx).1 hh h
      simp [P,h,hn,add_mul]
    · have hn : H (-x) := (hH x hx).2 h
      simp [P,h,hn,add_mul,add_comm]

theorem Pinj (c : K) (H : K → Prop)
    (hc : ¬IsSquare c) (hc0 : c ≠ 0)
    (hH : ∀ x, x ≠ 0 → (H (-x) ↔ ¬H x)) :
    Function.Injective (P c H) := by
  classical
  have hz (x : K) : P c H x = 0 ↔ x = 0 := by
    by_cases h : H x <;> simp [P,h,hc0]
  intro x y he
  by_cases hx : x = 0
  · exact hx.trans ((hz y).1 (by rw [← he,hx,Pzero])).symm
  by_cases hy : y = 0
  · exact ((hz x).1 (by rw [he,hy,Pzero])).trans hy.symm
  by_cases h : H x <;> by_cases h' : H y
  · have hh : x^2=y^2 := by simpa [P,h,h'] using he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hn|hn
    · exact hn
    · have hh' : H (-y) := hn ▸ h
      exact False.elim ((hH y hy).1 hh' h')
  · exact False.elim (noCross c x y hc hy (by simpa [P,h,h'] using he))
  · exact False.elim (noCross c y x hc hx (by simpa [P,h,h'] using he.symm))
  · have hh : x^2=y^2 := mul_left_cancel₀ hc0 (by simpa [P,h,h'] using he)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hn|hn
    · exact hn
    · exact False.elim (h (hn ▸ (hH y hy).2 h'))

/-- Pair sums are nonzero away from 0 and distinguish reflection orbits. -/
theorem pairInj (c : K) (H : K → Prop) (hc1 : c ≠ -1)
    (hH : ∀ x, x ≠ 0 → (H (-x) ↔ ¬H x)) (x y : K) :
    (P c H x + P c H (-x) = 0 ↔ x = 0) ∧
    (P c H x + P c H (-x) = P c H y + P c H (-y) ↔ x=y ∨ x= -y) := by
  have hcn : 1+c ≠ 0 := fun h => hc1 (eq_neg_of_add_eq_zero_right h)
  rw [Ppair c H hH x,Ppair c H hH y]
  constructor
  · simp [hcn]
  · constructor
    · intro h
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hcn h)
    · intro h
      rw [sq_eq_sq_iff_eq_or_eq_neg.mpr h]

/-- The exact reusable permutation lemma: fixing zero, zero total
sum, and reflection-pair sums separating all reflection orbits. -/
theorem existsPermutation [Fintype K] (hchar : ringChar K ≠ 2)
    (hcard : 5 ≤ Fintype.card K) :
    ∃ f : K → K, Function.Bijective f ∧ f 0 = 0 ∧ (∑ x, f x) = 0 ∧
      (∀ x, f x + f (-x) = 0 ↔ x = 0) ∧
      (∀ x y, f x + f (-x) = f y + f (-y) ↔ x=y ∨ x= -y) := by
  classical
  obtain ⟨c,hc0,hc1,hc⟩ := chooseC hchar hcard
  obtain ⟨H,hH⟩ := chooseHalf (K := K) hchar
  have hi := Pinj c H hc hc0 hH
  have hb : Function.Bijective (P c H) :=
    ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  have hsum : (∑ x : K, P c H x) = 0 := by
    let e := Equiv.ofBijective (P c H) hb
    calc
      _ = ∑ x : K, x := e.sum_comp id
      _ = 0 := by
        simpa using FiniteField.sum_pow_lt_card_sub_one K 1 (by omega)
  exact ⟨P c H,hb,Pzero c H,hsum,fun x => (pairInj c H hc1 hH x x).1,
    fun x y => (pairInj c H hc1 hH x y).2⟩

#print axioms noCross
#print axioms Pzero
#print axioms existsPermutation
#print axioms chooseC
#print axioms chooseHalf
#print axioms Ppair
#print axioms Pinj
#print axioms pairInj
end CyclePilotNonsquare
