import CyclePilotMarkedResidue

/-! Root-to-actual-odd-part compact C8 packs. The root cosine tag
includes a nonzero ternary marker. Signed injection is preserved through
the excess lift even when the first projection alone has collisions. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotCompactEightfold
open CyclePilotResidueBlock CyclePilotEvenRoot CyclePilotMarkedResidue

structure RootData (N : ℕ) (F S : Type*) [AddCommGroup F] [AddCommGroup S] where
  C : ZMod N→F×ZMod 3
  U : ZMod N→F
  V : ZMod N→S
  Cr : ∀ a,C (-a)=C a
  Ce : ∀ a b,C a=C b → b=a ∨ b= -a
  Cn : ∀ a b,C a≠ -C b
  Cm : ∀ a,(C a).2≠0
  Ur : ∀ a,U (-a)=-U a
  Ui : Function.Injective U
  U0 : U 0=0
  Vr : ∀ a,V (-a)=-V a
  Vi : Function.Injective V
  Cf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,
    ∑ l : Fin p,C (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0
  Uf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,
    ∑ l : Fin p,U (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0
  Vf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,
    ∑ l : Fin p,V (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0

structure RowData (m : ℕ) (E O : Type*) [AddCommGroup E] [AddCommGroup O] where
  C : ZMod m→E
  S : ZMod m→E
  U : ZMod m→O
  Cr : ∀ a,C (-a)=C a
  Ce : ∀ a b,C a=C b → a=b ∨ a= -b
  Cn : ∀ a b,C a≠ -C b
  C0 : ∀ a,C a≠0
  Sr : ∀ a,S (-a)=-S a
  Si : Function.Injective S
  S0 : S 0=0
  Un : ∀ a b,U a≠ -U b
  Ui : Function.Injective U
  U0 : ∀ a,U a≠0
  CS : ∀ a b,C a≠S b
  CSn : ∀ a b,C a≠ -S b
  Cf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ a,
    ∑ l : Fin p,C (a+(l:ℕ) • ((m/p:ℕ):ZMod m))=0
  Sf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ a,
    ∑ l : Fin p,S (a+(l:ℕ) • ((m/p:ℕ):ZMod m))=0
  Uf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ a,
    ∑ l : Fin p,U (a+(l:ℕ) • ((m/p:ℕ):ZMod m))=0

variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {F S : Type*} [AddCommGroup F] [AddCommGroup S]

def sineEmbed : F×ZMod M→+((F×ZMod 3)×ZMod M) where
  toFun a := ((a.1,0),a.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sineEmbed_inj : Function.Injective (sineEmbed (M:=M) (F:=F)) := by
  intro a c h
  exact Prod.ext (congrArg (fun x : (F×ZMod 3)×ZMod M=>x.1.1) h) (congrArg (fun x : (F×ZMod 3)×ZMod M=>x.2) h)

noncomputable def lift (R : RootData N F S)
    (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N) :
    RowData (M*N) ((F×ZMod 3)×ZMod M) ((S×ZMod M)×ZMod 3) := by
  classical
  let b := (M-1)/2
  have hM : M=2*b+1 := by obtain ⟨k,hk⟩ := hoM; dsimp [b]; omega
  let v := rootModMask (N:=N) M
  let w := rootModMask (N:=N) 3
  have hu : ∀ a,IsUnit (v a) := rootModMask_unit M hoM
  have hvf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,
    ∑ l : Fin p,v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := rootModMask_fibre M hoN hsq
  have hwf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,
    ∑ l : Fin p,w (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := rootModMask_fibre 3 hoN hsq
  have hwr : ∀ a,w (-a)=w a := rootModMask_reflect 3
  have hw0 (a : ZMod N) : w a≠0 := (rootModMask_unit 3 (by decide) a).ne_zero
  let H : ZMod N→F×ZMod 3 := fun a=>(R.U a,w a)
  have hHi : Function.Injective H := fun _ _ h=>R.Ui (congrArg Prod.fst h)
  have hHn : ∀ a c,H a≠ -H c := marked_no_opposite R.U w R.Ui R.Ur hwr hw0
  have hHf (p : ℕ) (hp : Nat.Prime p) (hd : p∣N) (a : ZMod N) :
      ∑ l : Fin p,H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
    apply Prod.ext
    · simpa only [H,Prod.fst_sum,Prod.fst_zero] using R.Uf p hp hd a
    · simpa only [H,Prod.snd_sum,Prod.snd_zero] using hwf p hp hd a
  let C : ZMod (M*N)→(F×ZMod 3)×ZMod M := residueLabel b R.C H v
  let A : ZMod (M*N)→F×ZMod M := sineResidue b R.U v
  let V : ZMod (M*N)→S×ZMod M := sineResidue b R.V v
  let W : ZMod (M*N)→ZMod 3 := centeredMask b w
  have hCr := residueLabel_reflect b hM R.C H v R.Cr
  have hCn := residueLabel_avoid_neg b hM R.C H v R.Cr R.Cn hHn hu
  have hCm : ∀ a,(C a).1.2≠0 := residueLabel_marker_nonzero b hM R.C H v R.Cr R.Cm hw0
  have hAr : ∀ a,A (-a)=-A a := sineResidue_reflect b hM R.U v R.Ur (rootModMask_reflect M)
  have hAi := sineResidue_injective b R.U v R.Ui hu
  have hVr := sineResidue_reflect b hM R.V v R.Vr (rootModMask_reflect M)
  have hVi := sineResidue_injective b R.V v R.Vi hu
  have hWr := centeredMask_reflect b hM w hwr
  have hW0 : ∀ a : ZMod (M*N), W a≠0 := centeredMask_nonzero b w hw0
  have hUn : ∀ a c,(V a,W a)≠ -(V c,W c) :=
    marked_no_opposite V W hVi hVr hWr hW0
  refine {
    C := C
    S := fun a=>sineEmbed (A a)
    U := fun a=>(V a,W a)
    Cr := hCr
    Ce := ?_
    Cn := hCn
    C0 := fun a he=>hCm a (congrArg (fun z : (F×ZMod 3)×ZMod M=>z.1.2) he)
    Sr := fun a=>by rw [hAr,map_neg]
    Si := sineEmbed_inj.comp hAi
    S0 := by rw [show A 0=0 from sineResidue_zero b R.U v R.U0,map_zero]
    Un := hUn
    Ui := fun _ _ he=>hVi (congrArg Prod.fst he)
    U0 := fun a he=>hW0 a (congrArg Prod.snd he)
    CS := fun a c he=>hCm a (congrArg (fun z : (F×ZMod 3)×ZMod M=>z.1.2) he)
    CSn := fun a c he=>hCm a (by simpa [sineEmbed] using congrArg (fun z : (F×ZMod 3)×ZMod M=>z.1.2) he)
    Cf := ?_
    Sf := ?_
    Uf := ?_
  }
  · intro a c he
    rcases residueLabel_separates b hM (by omega : b<M) R.C H v R.Cr R.Ce hHi hu a c he with h|h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,neg_neg])
  · intro p hp hd a
    exact residueLabel_fibre_zero b R.C H v p (hcover p hp hd)
      (R.Cf p hp (hcover p hp hd)) (hHf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) a
  · intro p hp hd a
    rw [← map_sum]
    rw [sineResidue_fibre b R.U v p (hcover p hp hd)
      (R.Uf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) a,map_zero]
  · intro p hp hd a
    apply Prod.ext
    · simpa only [Prod.fst_sum,Prod.fst_zero] using sineResidue_fibre b R.V v p (hcover p hp hd)
        (R.Vf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) a
    · simpa only [Prod.snd_sum,Prod.snd_zero] using centeredMask_fibre b w p (hcover p hp hd)
        (hwf p hp (hcover p hp hd)) a

#print axioms lift
end CyclePilotCompactEightfold

