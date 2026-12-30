import CyclePilotResidueBlock

/-! Direct harmonic label lift on odd residue blocks. The high central
label separates reflection pairs; the fully injective high label and a
unit-valued top digit mask separate all noncentral canonical blocks. -/
open scoped BigOperators
namespace CyclePilotResidueBlock
open Finset
variable {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L] [NeZero (M*N)]
variable {F : Type*} [AddCommGroup F]

def lowLabel (G H : ZMod N → F) (v : ZMod N → ZMod L) (r : Fin M) (a : ZMod N) :
    F × ZMod L :=
  if r.val=0 then (G a,0) else (H a,(r.val:ZMod L)*v a)

def blockLabel (b : ℕ) (G H : ZMod N → F) (v : ZMod N → ZMod L)
    (r : Fin M) (a : ZMod N) : F × ZMod L :=
  if r.val≤b then lowLabel G H v r a
  else lowLabel G H v (mirrorResidue r) (mirrorHigh r a)

noncomputable def residueLabel (b : ℕ) (G H : ZMod N → F) (v : ZMod N → ZMod L)
    (j : ZMod (M*N)) : F × ZMod L :=
  let z := (blockEquiv M N).symm j
  blockLabel b G H v z.1 z.2

theorem residueLabel_block (b : ℕ) (G H : ZMod N → F) (v : ZMod N → ZMod L)
    (r : Fin M) (a : ZMod N) :
    residueLabel b G H v (blockEquiv M N (r,a))=blockLabel b G H v r a := by
  simp [residueLabel]

theorem mirrorResidue_involutive : Function.Involutive (mirrorResidue (M:=M)) := by
  intro r
  apply Fin.ext
  by_cases hr : r.val=0
  · simp [mirrorResidue,hr]
  · have hh := mirrorResidue_val_pos r hr
    have hr' : (mirrorResidue r).val≠0 := by omega
    rw [mirrorResidue_val_pos _ hr',hh]
    omega

theorem mirrorHigh_involutive (r : Fin M) (a : ZMod N) :
    mirrorHigh (mirrorResidue r) (mirrorHigh r a)=a := by
  by_cases hr : r.val=0
  · simp [mirrorHigh,mirrorResidue,hr]
  · have hh := mirrorResidue_val_pos r hr
    have hr' : (mirrorResidue r).val≠0 := by omega
    simp [mirrorHigh,hr,hr'] <;> abel

theorem blockLabel_mirror (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N → F) (v : ZMod N → ZMod L) (hs : ∀ a, G (-a)=G a)
    (r : Fin M) (a : ZMod N) :
    blockLabel b G H v (mirrorResidue r) (mirrorHigh r a)=blockLabel b G H v r a := by
  by_cases hr : r.val=0
  · simp [blockLabel,lowLabel,mirrorResidue,mirrorHigh,hr,hs]
  · have hm := mirrorResidue_val_pos r hr
    by_cases h : r.val≤b
    · have hm' : ¬ (mirrorResidue r).val≤b := by omega
      rw [blockLabel,if_neg hm',mirrorResidue_involutive,mirrorHigh_involutive,blockLabel,if_pos h]
    · have hm' : (mirrorResidue r).val≤b := by omega
      rw [blockLabel,if_pos hm',blockLabel,if_neg h]

theorem residueLabel_reflect (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N → F) (v : ZMod N → ZMod L) (hs : ∀ a, G (-a)=G a)
    (j : ZMod (M*N)) :
    residueLabel b G H v (-j)=residueLabel b G H v j := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective j
  rw [← blockEquiv_mirror,residueLabel_block,residueLabel_block,blockLabel_mirror b hM G H v hs]

theorem lowLabel_nonzero (b : ℕ) (hL : b<L)
    (G H : ZMod N → F) (v : ZMod N → ZMod L) (hu : ∀ a, IsUnit (v a))
    (r : Fin M) (a : ZMod N) (hr : r.val≠0) (hb : r.val≤b) :
    (lowLabel G H v r a).2≠0 := by
  intro h
  simp only [lowLabel,if_neg hr] at h
  have hh : (r.val:ZMod L)=0 := (hu a).mul_right_cancel (by simpa using h)
  have he := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (by omega : r.val<L),ZMod.val_zero] at he
  exact hr he

/-- Canonical low residue tags distinguish either an identical pair or the
two central reflection partners. -/
theorem lowLabel_separates (b : ℕ) (hL : b<L)
    (G H : ZMod N → F) (v : ZMod N → ZMod L)
    (hG : ∀ a c, G a=G c → c=a ∨ c= -a)
    (hH : Function.Injective H) (hu : ∀ a, IsUnit (v a))
    (r s : Fin M) (a c : ZMod N) (hr : r.val≤b) (ht : s.val≤b)
    (he : lowLabel G H v r a=lowLabel G H v s c) :
    blockEquiv M N (s,c)=blockEquiv M N (r,a) ∨
      blockEquiv M N (s,c)= -blockEquiv M N (r,a) := by
  by_cases hr0 : r.val=0 <;> by_cases hs0 : s.val=0
  · have hh := congrArg Prod.fst he
    simp [lowLabel,hr0,hs0] at hh
    have hsr : s=r := Fin.ext (hs0.trans hr0.symm)
    subst s
    rcases hG a c hh with h|h
    · subst c; exact Or.inl rfl
    · right
      subst c
      rw [blockEquiv_apply,blockEquiv_apply]
      simp [hr0,embed_neg]
  · exact False.elim (lowLabel_nonzero b hL G H v hu s c hs0 ht (by
      rw [← he]
      simp [lowLabel,hr0]))
  · exact False.elim (lowLabel_nonzero b hL G H v hu r a hr0 hr (by
      rw [he]
      simp [lowLabel,hs0]))
  · have hh := congrArg Prod.fst he
    simp [lowLabel,hr0,hs0] at hh
    have hac := hH hh
    subst c
    have hh' := congrArg Prod.snd he
    simp [lowLabel,hr0,hs0] at hh'
    have hh'' : (r.val:ZMod L)=(s.val:ZMod L) := (hu a).mul_right_cancel hh'
    have hval := congrArg ZMod.val hh''
    rw [ZMod.val_natCast_of_lt (by omega : r.val<L),ZMod.val_natCast_of_lt (by omega : s.val<L)] at hval
    have hrs : r=s := Fin.ext hval
    subst s
    exact Or.inl rfl

/-- Every actual index has a canonical low-half residue representative,
possibly after reflection, carrying the same label. -/
theorem residueLabel_canonical (b : ℕ) (hM : M=2*b+1)
    (G H : ZMod N → F) (v : ZMod N → ZMod L) (hs : ∀ a, G (-a)=G a)
    (j : ZMod (M*N)) :
    ∃ (r : Fin M) (a : ZMod N), r.val≤b ∧
      (blockEquiv M N (r,a)=j ∨ blockEquiv M N (r,a)= -j) ∧
      residueLabel b G H v j=lowLabel G H v r a := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective j
  by_cases h : r.val≤b
  · refine ⟨r,a,h,Or.inl rfl,?_⟩
    rw [residueLabel_block,blockLabel,if_pos h]
  · have hr : r.val≠0 := by omega
    have hm := mirrorResidue_val_pos r hr
    refine ⟨mirrorResidue r,mirrorHigh r a,by omega,Or.inr (blockEquiv_mirror r a),?_⟩
    rw [residueLabel_block,blockLabel,if_neg h]

theorem residueLabel_separates (b : ℕ) (hM : M=2*b+1) (hL : b<L)
    (G H : ZMod N → F) (v : ZMod N → ZMod L)
    (hs : ∀ a, G (-a)=G a) (hG : ∀ a c, G a=G c → c=a ∨ c= -a)
    (hH : Function.Injective H) (hu : ∀ a, IsUnit (v a))
    (x y : ZMod (M*N)) (he : residueLabel b G H v x=residueLabel b G H v y) :
    y=x ∨ y= -x := by
  obtain ⟨r,a,hr,hx,hxr⟩ := residueLabel_canonical b hM G H v hs x
  obtain ⟨s,c,ht,hy,hys⟩ := residueLabel_canonical b hM G H v hs y
  have hh := lowLabel_separates b hL G H v hG hH hu r s a c hr ht (hxr.symm.trans (he.trans hys))
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hh with hh|hh <;>
    rw [hx,hy] at hh
  all_goals first | exact Or.inl hh | exact Or.inr hh |
    exact Or.inl (neg_injective hh) | exact Or.inr (neg_injective (by simpa using hh)) |
    exact Or.inl (by simpa using congrArg Neg.neg hh) |
    exact Or.inr (by simpa using congrArg Neg.neg hh) | simp_all

#print axioms residueLabel_reflect
#print axioms lowLabel_nonzero
#print axioms lowLabel_separates
#print axioms residueLabel_canonical
#print axioms residueLabel_separates
end CyclePilotResidueBlock

