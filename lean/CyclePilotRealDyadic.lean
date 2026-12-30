import CyclePilotRealOddPrime

/-! Remaining real-spectrum relation bridge for pure powers of two.
Use the verified prime-excluded invariance with empty product, then the
actual two-element fibre partition and integer coefficient pairing. -/

open scoped BigOperators
namespace CyclePilotProjection
open Finset
variable {m : ℕ} [NeZero (m*2)]

def halfReflect (j : Fin m) : Fin m :=
  ⟨if j.val=0 then 0 else m-j.val, by split <;> omega⟩

theorem halfReflect_val_zero (j : Fin m) (hj : j.val=0) :
    (halfReflect j).val=0 := by simp [halfReflect,hj]

theorem halfReflect_val_pos (j : Fin m) (hj : 0<j.val) :
    (halfReflect j).val=m-j.val := by simp [halfReflect,show j.val≠0 by omega]

theorem halfReflect_involution : Function.Involutive (halfReflect (m:=m)) := by
  intro j
  apply Fin.ext
  by_cases hj : j.val=0
  · have he := halfReflect_val_zero j hj
    rw [halfReflect_val_zero _ he, hj]
  · have hp : 0<j.val := by omega
    have he := halfReflect_val_pos j hp
    have hq : 0<(halfReflect j).val := by rw [he]; omega
    rw [halfReflect_val_pos _ hq, he]
    omega

/-- Half-period addition has order two, and the two reflected exponents
are explicit on the strict positive half interval. -/
theorem half_cast_add_self : (m:ZMod (m*2)) + (m:ZMod (m*2))=0 := by
  rw [← Nat.cast_add, show m+m=m*2 by omega]
  simp

theorem half_cast_neg : -(m:ZMod (m*2)) = (m:ZMod (m*2)) := by
  exact (eq_neg_of_add_eq_zero_left (half_cast_add_self (m:=m))).symm

theorem half_reflect_cast (j : Fin m) (hj : 0<j.val) :
    ((halfReflect j).val : ZMod (m*2)) = (m : ZMod (m*2)) - (j.val:ZMod (m*2)) := by
  rw [halfReflect_val_pos j hj, Nat.cast_sub j.isLt.le]

theorem half_reflect_cast_add (j : Fin m) (hj : 0<j.val) :
    ((halfReflect j).val : ZMod (m*2)) + (m : ZMod (m*2)) = -(j.val:ZMod (m*2)) := by
  rw [half_reflect_cast j hj]
  calc
    (m:ZMod (m*2)) - (j.val:ZMod (m*2)) + m = (m:ZMod (m*2))+m-j.val := by abel
    _ = _ := by rw [half_cast_add_self, zero_sub]

theorem half_reflect_cast_negadd (j : Fin m) (hj : 0<j.val) :
    -((j.val:ZMod (m*2))+(m : ZMod (m*2))) = ((halfReflect j).val:ZMod (m*2)) := by
  rw [half_reflect_cast j hj, neg_add, half_cast_neg]
  abel

def halfCoeff (v : ZMod (m*2) → ℤ) (j : Fin m) : ℤ :=
  v (j.val:ZMod (m*2)) - v ((j.val:ZMod (m*2))+m)

theorem half_pair {A : Type*} [AddCommGroup A]
    (v : ZMod (m*2) → ℤ) (f : ZMod (m*2) → A)
    (hf : ∀ j, f (j+(m:ZMod (m*2))) = -f j) :
    pair v f = ∑ j : Fin m, halfCoeff v j • f (j.val:ZMod (m*2)) := by
  let e := fibreEquiv 2 m
  unfold pair
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [e, fibreEquiv_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    zero_nsmul, one_nsmul, add_zero, halfCoeff, hf, smul_neg, sub_eq_add_neg, add_smul, neg_smul]

theorem halfCoeff_zero (v : ZMod (m*2) → ℤ)
    (hu : ∀ j, (v+reversal v) (j+(m:ZMod (m*2))) = (v+reversal v) j)
    (j : Fin m) (hj : j.val=0) : halfCoeff v j=0 := by
  have hh := hu 0
  simp only [Pi.add_apply, reversal, zero_add, neg_zero, half_cast_neg] at hh
  unfold halfCoeff
  simp only [hj, Nat.cast_zero, zero_add]
  omega

theorem halfCoeff_reflect (v : ZMod (m*2) → ℤ)
    (hu : ∀ j, (v+reversal v) (j+(m:ZMod (m*2))) = (v+reversal v) j)
    (j : Fin m) (hj : 0<j.val) : halfCoeff v (halfReflect j)=halfCoeff v j := by
  have hh := hu (j.val:ZMod (m*2))
  simp only [Pi.add_apply, reversal, half_reflect_cast_negadd j hj] at hh
  unfold halfCoeff
  rw [half_reflect_cast_add j hj]
  omega

/-- The pure dyadic branch; the negative fixed point condition is stated
directly as half-shift equals reflection (the zero eigenvalue). -/
theorem real_relation_only_two {A : Type*} [AddCommGroup A]
    (hprime : ∀ p : ℕ, Nat.Prime p → p ∣ m*2 → p=2)
    (v : ZMod (m*2) → ℤ) (f : ZMod (m*2) → A)
    (hv : ∑ j, (v j : ℂ) * CyclePilotFourier.eigenvalue j = 0)
    (hs : ∀ j, f (-j)=f j)
    (hf : ∀ j, f (j+(m:ZMod (m*2))) = -f j)
    (hzero : ∀ j : ZMod (m*2), j+(m:ZMod (m*2))= -j → f j=0) :
    pair v f = 0 := by
  have hroot := real_root_word v hv
  have hinv := prime_excluded_invariance (v+reversal v) hroot 2 [] (by
    intro r hr hd hne
    exact False.elim (hne (hprime r hr hd)))
  have hdiv : m*2/2=m := by omega
  simp only [projection, hdiv] at hinv
  have hu (j : ZMod (m*2)) :
      (v+reversal v) (j+(m:ZMod (m*2))) = (v+reversal v) j := by
    have hh := congrFun hinv (j+(m:ZMod (m*2)))
    simpa [shift] using hh.symm
  rw [half_pair v f hf]
  refine Finset.sum_ninvolution (s := Finset.univ)
    (f := fun j : Fin m => halfCoeff v j • f (j.val:ZMod (m*2)))
    halfReflect ?_ ?_ ?_ ?_
  · intro j
    by_cases hj : j.val=0
    · have hz := halfCoeff_zero v hu j hj
      have hz' := halfCoeff_zero v hu (halfReflect j) (halfReflect_val_zero j hj)
      simp [hz,hz']
    · have hpos : 0<j.val := by omega
      have hsym : f ((halfReflect j).val:ZMod (m*2)) = - f (j.val:ZMod (m*2)) := by
        rw [← half_reflect_cast_negadd j hpos, hs, hf]
      rw [halfCoeff_reflect v hu j hpos, hsym, smul_neg, add_neg_cancel]
  · intro j hj hfix
    apply hj
    by_cases h : j.val=0
    · simp [halfCoeff_zero v hu j h]
    · have hpos : 0<j.val := by omega
      have hz := half_reflect_cast_add j hpos
      rw [hfix] at hz
      simp [hzero _ hz]
  · intro j
    exact Finset.mem_univ _
  · exact halfReflect_involution

#print axioms halfReflect
#print axioms halfReflect_involution
#print axioms half_cast_add_self
#print axioms half_cast_neg
#print axioms half_reflect_cast
#print axioms half_reflect_cast_add
#print axioms half_reflect_cast_negadd
#print axioms half_pair
#print axioms halfCoeff_zero
#print axioms halfCoeff_reflect
#print axioms real_relation_only_two

end CyclePilotProjection

