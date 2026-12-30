import CyclePilotEvenRootMask

/-! Signed real-root residue lift. Retains the full odd excess modulus,
rather than the earlier compressed unsigned residue tags. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotResidueBlock
open Finset
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {F : Type*} [AddCommGroup F]

theorem lowLabel_no_opposite (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N→F) (v : ZMod N→ZMod M)
    (hG : ∀ a c,G a≠ -G c)
    (hHi : Function.Injective H) (hHr : ∀ a,H (-a)=-H a)
    (hu : ∀ a,IsUnit (v a)) (hvr : ∀ a,v (-a)=v a)
    (r s : Fin M) (a c : ZMod N) (hr : r.val≤b) (ht : s.val≤b) :
    lowLabel G H v r a≠ -lowLabel G H v s c := by
  intro he
  by_cases hr0 : r.val=0 <;> by_cases hs0 : s.val=0
  · apply hG a c
    simpa [lowLabel,hr0,hs0] using congrArg Prod.fst he
  · apply lowLabel_nonzero b (by omega : b<M) G H v hu s c hs0 ht
    have hh := congrArg Prod.snd he
    simpa [lowLabel,hr0] using hh.symm
  · apply lowLabel_nonzero b (by omega : b<M) G H v hu r a hr0 hr
    have hh := congrArg Prod.snd he
    simpa [lowLabel,hs0] using hh
  · have hh : H a=-H c := by simpa [lowLabel,hr0,hs0] using congrArg Prod.fst he
    have hec : a= -c := hHi (hh.trans (hHr c).symm)
    have hv : v a=v c := by rw [hec,hvr]
    have hh' : (r.val:ZMod M)*v a=-((s.val:ZMod M)*v c) := by
      simpa [lowLabel,hr0,hs0] using congrArg Prod.snd he
    rw [hv,← neg_mul] at hh'
    have hcast := (hu c).mul_right_cancel hh'
    have hz : ((r.val+s.val:ℕ):ZMod M)=0 := by
      push_cast
      rw [hcast,neg_add_cancel]
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega : r.val+s.val<M),ZMod.val_zero] at hval
    omega

theorem residueLabel_no_opposite (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N→F) (v : ZMod N→ZMod M)
    (hs : ∀ a,G (-a)=G a) (hG : ∀ a c,G a≠ -G c)
    (hHi : Function.Injective H) (hHr : ∀ a,H (-a)=-H a)
    (hu : ∀ a,IsUnit (v a)) (hvr : ∀ a,v (-a)=v a)
    (x y : ZMod (M*N)) :
    residueLabel b G H v x≠ -residueLabel b G H v y := by
  obtain ⟨r,a,hr,_,hx⟩ := residueLabel_canonical b hM G H v hs x
  obtain ⟨s,c,ht,_,hy⟩ := residueLabel_canonical b hM G H v hs y
  rw [hx,hy]
  exact lowLabel_no_opposite b hM G H v hG hHi hHr hu hvr r s a c hr ht

theorem residueLabel_signed_separates (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N→F) (v : ZMod N→ZMod M)
    (hs : ∀ a,G (-a)=G a) (hG : ∀ a c,G a≠ -G c)
    (hGi : ∀ a c,G a=G c → c=a ∨ c= -a)
    (hHi : Function.Injective H) (hHr : ∀ a,H (-a)=-H a)
    (hu : ∀ a,IsUnit (v a)) (hvr : ∀ a,v (-a)=v a)
    (x y : ZMod (M*N)) (u w : ℤ) (hu' : u=1 ∨ u=-1) (hw' : w=1 ∨ w=-1)
    (he : u • residueLabel b G H v x=w • residueLabel b G H v y) :
    u=w ∧ (x=y ∨ x= -y) := by
  have hsep := residueLabel_separates b hM (by omega : b<M) G H v hs hGi hHi hu x y
  have hneg := residueLabel_no_opposite b hM G H v hs hG hHi hHr hu hvr x y
  have hconvert : y=x ∨ y= -x → x=y ∨ x= -y := by
    rintro (h|h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,neg_neg])
  rcases hu' with rfl|rfl <;> rcases hw' with rfl|rfl
  · exact ⟨rfl,hconvert (hsep (by simpa using he))⟩
  · exact False.elim (hneg (by simpa using he))
  · exact False.elim (hneg (by simpa using congrArg Neg.neg he))
  · exact ⟨rfl,hconvert (hsep (by simpa using he))⟩

theorem residueLabel_nonzero_signed (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N→F) (v : ZMod N→ZMod M)
    (hs : ∀ a,G (-a)=G a) (hG : ∀ a c,G a≠ -G c)
    (hHi : Function.Injective H) (hHr : ∀ a,H (-a)=-H a)
    (hu : ∀ a,IsUnit (v a)) (hvr : ∀ a,v (-a)=v a)
    (x : ZMod (M*N)) : residueLabel b G H v x≠0 := by
  intro he
  exact residueLabel_no_opposite b hM G H v hs hG hHi hHr hu hvr x x (by rw [he,neg_zero])

#print axioms lowLabel_no_opposite
#print axioms residueLabel_no_opposite
#print axioms residueLabel_signed_separates
#print axioms residueLabel_nonzero_signed
end CyclePilotResidueBlock

