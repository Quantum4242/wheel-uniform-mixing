import CyclePilotSignedResidueSine
import CyclePilotFourfoldTupleReadout

/-! Marked harmonic labels and centered lifting of nonzero even masks
through arbitrary odd residue blocks. Used by compact mixed dyadic packs. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotMarkedResidue
open CyclePilotResidueBlock CyclePilotEvenRoot
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {F : Type*} [AddCommGroup F]

theorem lowLabel_avoid_neg (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N→F) (v : ZMod N→ZMod M)
    (hG : ∀ a c,G a≠ -G c) (hH : ∀ a c,H a≠ -H c)
    (hu : ∀ a,IsUnit (v a))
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
  · apply hH a c
    simpa [lowLabel,hr0,hs0] using congrArg Prod.fst he

theorem residueLabel_avoid_neg (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N→F) (v : ZMod N→ZMod M)
    (hs : ∀ a,G (-a)=G a) (hG : ∀ a c,G a≠ -G c)
    (hH : ∀ a c,H a≠ -H c) (hu : ∀ a,IsUnit (v a))
    (x y : ZMod (M*N)) :
    residueLabel b G H v x≠ -residueLabel b G H v y := by
  obtain ⟨r,a,hr,_,hx⟩ := residueLabel_canonical b hM G H v hs x
  obtain ⟨s,c,ht,_,hy⟩ := residueLabel_canonical b hM G H v hs y
  rw [hx,hy]
  exact lowLabel_avoid_neg b hM G H v hG hH hu r s a c hr ht

theorem residueLabel_marker_nonzero (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N→F×ZMod 3) (v : ZMod N→ZMod M)
    (hs : ∀ a,G (-a)=G a)
    (hG : ∀ a,(G a).2≠0) (hH : ∀ a,(H a).2≠0)
    (x : ZMod (M*N)) : (residueLabel b G H v x).1.2≠0 := by
  obtain ⟨r,a,hr,_,hx⟩ := residueLabel_canonical b hM G H v hs x
  rw [hx]
  by_cases h : r.val=0
  · simpa [lowLabel,h] using hG a
  · simpa [lowLabel,h] using hH a

theorem mod3_unit_ne_neg (x : ZMod 3) (hx : x≠0) : x≠ -x := by
  intro h
  have hh : (2:ZMod 3)*x=0 := by linear_combination h
  exact hx ((mul_eq_zero.mp hh).resolve_left (by decide))

theorem marked_no_opposite (H : ZMod N→F) (v : ZMod N→ZMod 3)
    (hHi : Function.Injective H) (hHr : ∀ a,H (-a)=-H a)
    (hvr : ∀ a,v (-a)=v a) (hv0 : ∀ a,v a≠0)
    (a c : ZMod N) :
    (H a,v a)≠ -(H c,v c) := by
  intro he
  have hh : H a=-H c := congrArg Prod.fst he
  have hec : a= -c := hHi (hh.trans (hHr c).symm)
  have hv : v a= -v c := congrArg Prod.snd he
  rw [hec,hvr] at hv
  exact mod3_unit_ne_neg _ (hv0 c) hv

def centeredMask (b : ℕ) (v : ZMod N→ZMod 3) (x : ZMod (M*N)) : ZMod 3 :=
  let z := (blockEquiv M N).symm x
  v (centeredHigh b z.1 z.2)

theorem centeredMask_block (b : ℕ) (v : ZMod N→ZMod 3) (r : Fin M) (a : ZMod N) :
    centeredMask b v (blockEquiv M N (r,a))=v (centeredHigh b r a) := by
  simp [centeredMask]

theorem centeredMask_reflect (b : ℕ) (hM : M=2*b+1)
    (v : ZMod N→ZMod 3) (hvr : ∀ a,v (-a)=v a) (x : ZMod (M*N)) :
    centeredMask b v (-x)=centeredMask b v x := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  rw [← blockEquiv_mirror,centeredMask_block,centeredMask_block,centeredHigh_mirror b hM,hvr]

theorem centeredMask_nonzero (b : ℕ) (v : ZMod N→ZMod 3) (hv0 : ∀ a,v a≠0) (x : ZMod (M*N)) :
    centeredMask b v x≠0 := hv0 _

theorem centeredMask_fibre (b : ℕ) (v : ZMod N→ZMod 3)
    (p : ℕ) (hp : p∣N)
    (hv : ∀ a,∑ l : Fin p,v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (j : ZMod (M*N)) :
    ∑ l : Fin p,centeredMask b v (j+(l:ℕ) • (((M*N)/p:ℕ):ZMod (M*N)))=0 := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective j
  simp_rw [blockEquiv_prime_shift r a p hp,centeredMask_block]
  have hc (l : Fin p) :
      centeredHigh b r (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=
        centeredHigh b r a+(l:ℕ) • ((N/p:ℕ):ZMod N) := by
    unfold centeredHigh
    split_ifs <;> abel
  simp_rw [hc]
  exact hv _

#print axioms residueLabel_avoid_neg
#print axioms residueLabel_marker_nonzero
#print axioms marked_no_opposite
#print axioms centeredMask_reflect
#print axioms centeredMask_nonzero
#print axioms centeredMask_fibre
end CyclePilotMarkedResidue

