import CyclePilotSignedResidueCos

/-! Centered signed full-root residue lift. The low coordinate is
a residue modulo M and the high coordinate is corrected by one when the
low representative is negative. This avoids a second signed decoder. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotResidueBlock
open Finset
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {F : Type*} [AddCommGroup F]

def centeredHigh (b : ℕ) (r : Fin M) (a : ZMod N) : ZMod N :=
  if r.val≤b then a else a+1

def sineBlock (b : ℕ) (H : ZMod N→F) (v : ZMod N→ZMod M)
    (r : Fin M) (a : ZMod N) : F×ZMod M :=
  (H (centeredHigh b r a),(r.val:ZMod M)*v (centeredHigh b r a))

def sineResidue (b : ℕ) (H : ZMod N→F) (v : ZMod N→ZMod M)
    (x : ZMod (M*N)) : F×ZMod M :=
  let z := (blockEquiv M N).symm x
  sineBlock b H v z.1 z.2

theorem sineResidue_block (b : ℕ) (H : ZMod N→F) (v : ZMod N→ZMod M)
    (r : Fin M) (a : ZMod N) :
    sineResidue b H v (blockEquiv M N (r,a))=sineBlock b H v r a := by
  simp [sineResidue]

theorem centeredHigh_mirror (b : ℕ) (hM : M=2*b+1) (r : Fin M) (a : ZMod N) :
    centeredHigh b (mirrorResidue r) (mirrorHigh r a)= -centeredHigh b r a := by
  by_cases hr : r.val=0
  · simp [centeredHigh,mirrorResidue,mirrorHigh,hr]
  · have hm := mirrorResidue_val_pos r hr
    by_cases h : r.val≤b
    · have hm' : ¬ (mirrorResidue r).val≤b := by omega
      simp [centeredHigh,mirrorHigh,hr,h,hm']
    · have hm' : (mirrorResidue r).val≤b := by omega
      simp [centeredHigh,mirrorHigh,hr,h,hm',sub_eq_add_neg] <;> abel

theorem mirrorResidue_cast (r : Fin M) :
    ((mirrorResidue r).val:ZMod M)= -(r.val:ZMod M) := by
  by_cases hr : r.val=0
  · simp [mirrorResidue,hr]
  · rw [mirrorResidue_val_pos r hr,Nat.cast_sub r.isLt.le,ZMod.natCast_self,zero_sub]

theorem sineResidue_reflect (b : ℕ) (hM : M=2*b+1)
    (H : ZMod N→F) (v : ZMod N→ZMod M)
    (hH : ∀ a,H (-a)=-H a) (hv : ∀ a,v (-a)=v a) (x : ZMod (M*N)) :
    sineResidue b H v (-x)= -sineResidue b H v x := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  rw [← blockEquiv_mirror,sineResidue_block,sineResidue_block]
  simp [sineBlock,centeredHigh_mirror b hM,mirrorResidue_cast,hH,hv,neg_mul]

theorem sineResidue_injective (b : ℕ)
    (H : ZMod N→F) (v : ZMod N→ZMod M)
    (hH : Function.Injective H) (hu : ∀ a,IsUnit (v a)) :
    Function.Injective (sineResidue b H v) := by
  intro x y he
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  obtain ⟨⟨s,c⟩,rfl⟩ := (blockEquiv M N).surjective y
  rw [sineResidue_block,sineResidue_block] at he
  have ha : centeredHigh b r a=centeredHigh b s c := hH (congrArg Prod.fst he)
  have hh : (r.val:ZMod M)*v (centeredHigh b r a)=(s.val:ZMod M)*v (centeredHigh b r a) := by
    have h := congrArg Prod.snd he
    simpa [sineBlock,← ha] using h
  have hs := congrArg ZMod.val ((hu _).mul_right_cancel hh)
  rw [ZMod.val_natCast_of_lt r.isLt,ZMod.val_natCast_of_lt s.isLt] at hs
  have hr : r=s := Fin.ext hs
  subst s
  by_cases h : r.val≤b
  · have hc : a=c := by simpa [centeredHigh,h] using ha
    rw [hc]
  · have hc : a+1=c+1 := by simpa [centeredHigh,h] using ha
    rw [add_right_cancel hc]

theorem sineResidue_zero (b : ℕ) (H : ZMod N→F) (v : ZMod N→ZMod M)
    (h0 : H 0=0) : sineResidue b H v 0=0 := by
  have hz : blockEquiv M N (⟨0,Nat.pos_of_ne_zero (NeZero.ne M)⟩,0)=0 := by
    rw [blockEquiv_apply,embed_zero]
    simp
  rw [← hz,sineResidue_block]
  simp [sineBlock,centeredHigh,h0]

theorem sineResidue_fibre (b : ℕ) (H : ZMod N→F) (v : ZMod N→ZMod M)
    (p : ℕ) (hp : p∣N)
    (hH : ∀ a,∑ l : Fin p,H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hv : ∀ a,∑ l : Fin p,v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (j : ZMod (M*N)) :
    ∑ l : Fin p,sineResidue b H v (j+(l:ℕ) • (((M*N)/p:ℕ):ZMod (M*N)))=0 := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective j
  simp_rw [blockEquiv_prime_shift r a p hp,sineResidue_block]
  have hc (l : Fin p) :
      centeredHigh b r (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=
      centeredHigh b r a+(l:ℕ) • ((N/p:ℕ):ZMod N) := by
    unfold centeredHigh
    split_ifs <;> abel
  simp_rw [sineBlock,hc]
  apply Prod.ext
  · simp only [Prod.fst_sum,Prod.fst_zero,hH]
  · simp only [Prod.snd_sum,Prod.snd_zero,← mul_sum,hv,mul_zero]

#print axioms centeredHigh_mirror
#print axioms sineResidue_reflect
#print axioms sineResidue_injective
#print axioms sineResidue_zero
#print axioms sineResidue_fibre
end CyclePilotResidueBlock

