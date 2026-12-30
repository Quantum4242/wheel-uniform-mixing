import CyclePilotSixteenRows
import CyclePilotDyadicMixedRegular
import CyclePilotMarkedSeven
import CyclePilotSixteenMixedTuple

/-! Transfer seven-marker signed class data through arbitrary exponents. -/
noncomputable section
namespace CyclePilotSixteenLift
open scoped BigOperators
open Finset CyclePilotSixteenRows CyclePilotSixteenMixed CyclePilotResidueBlock CyclePilotEvenRoot
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {F : Type*} [AddCommGroup F]

structure Root (N : ℕ) (F : Type*) [AddCommGroup F] where
  G : ZMod N → F
  H : ZMod N → F
  c : ZMod N → ZMod 7
  d : ZMod N → ZMod 7
  Gref : ∀ x,G (-x)=G x
  Href : ∀ x,H (-x)= -H x
  cref : ∀ x,c (-x)=c x
  dref : ∀ x,d (-x)=d x
  Hinj : Function.Injective H
  cn : ∀ x,c x≠0
  dn : ∀ x,d x≠0
  Geq : ∀ x y,G x=G y → sameClass (c x) (c y) → x=y ∨ x= -y
  Gopp : ∀ x y,G x= -G y → ¬sameClass (c x) (c y)
  GH : ∀ x y,G x=H y ∨ G x= -H y → ¬sameClass (c x) (d y)
  H0 : H 0=0
  Gf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,∑ l : Fin p,G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0
  Hf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,∑ l : Fin p,H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0
  cf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,∑ l : Fin p,c (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0
  df : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,∑ l : Fin p,d (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0

def rootCos (B : Root N F) (x : ZMod N) : F×ZMod 7 := (B.G x,B.c x)
def rootReg (B : Root N F) (x : ZMod N) : F×ZMod 7 := (B.H x,2*B.d x)
theorem rootCos_ref (B : Root N F) (a : ZMod N) : rootCos B (-a)=rootCos B a := Prod.ext (B.Gref _) (B.cref _)
theorem rootCos_inj (B : Root N F) (a c : ZMod N) (h : rootCos B a=rootCos B c) : c=a ∨ c= -a := by
  rcases B.Geq a c (congrArg Prod.fst h) (Or.inl (congrArg Prod.snd h)) with hh|hh
  · left; exact hh.symm
  · right; simpa using congrArg Neg.neg hh.symm
theorem rootCos_noopp (B : Root N F) (a c : ZMod N) : rootCos B a≠ -rootCos B c :=
  fun h=>B.Gopp a c (congrArg Prod.fst h) (Or.inr (congrArg Prod.snd h))
theorem rootReg_noopp (B : Root N F) (a c : ZMod N) : rootReg B a≠ -rootReg B c :=
  CyclePilotMarkedSeven.marked_no_opposite B.H (fun a=>2*B.d a) B.Hinj B.Href
    (fun a=>by rw [B.dref]) (fun a=>mul_ne_zero (by decide) (B.dn a)) a c

theorem two_marker_separate (d : ZMod 7) (hd : d≠0) : ¬sameClass (2*d) d := by
  exact (by decide : ∀ d:ZMod 7,d≠0 → ¬sameClass (2*d) d) d hd

def lift (B : Root N F) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N) :
    Rows (M*N) ((F×ZMod 7)×ZMod M) := by
  classical
  let b := (M-1)/2
  have hM : M=2*b+1 := by obtain ⟨k,hk⟩ := hoM; dsimp [b]; omega
  let v := rootModMask (N:=N) M
  have hu := rootModMask_unit (N:=N) M hoM
  have hvf := rootModMask_fibre M hoN hsq
  let C : ZMod (M*N)→(F×ZMod 7)×ZMod M := residueLabel b (rootCos B) (rootReg B) v
  let A : ZMod (M*N)→F×ZMod M := sineResidue b B.H v
  let W : ZMod (M*N)→ZMod 7 := CyclePilotMarkedSeven.centeredMask b B.d
  let S : ZMod (M*N) → ((F×ZMod 7)×ZMod M) := fun x=>(((A x).1,0),(A x).2)
  let R : ZMod (M*N) → ((F×ZMod 7)×ZMod M) := fun x=>(((A x).1,W x),(A x).2)
  let Q : ZMod (M*N) → ((F×ZMod 7)×ZMod M) := fun x=>(((A x).1,2*W x),(A x).2)
  have hr := rootCos_ref B
  have hCr := residueLabel_reflect b hM (rootCos B) (rootReg B) v hr
  have hCm := CyclePilotMarkedSeven.residueLabel_marker_nonzero b hM (rootCos B) (rootReg B) v hr B.cn
    (fun a=>mul_ne_zero (by decide) (B.dn a))
  have hAr : ∀ x : ZMod (M*N), A (-x)= -A x := sineResidue_reflect b hM B.H v B.Href (rootModMask_reflect M)
  have hAi := sineResidue_injective b B.H v B.Hinj hu
  have hWr : ∀ x : ZMod (M*N), W (-x)=W x := CyclePilotMarkedSeven.centeredMask_reflect b hM B.d B.dref
  have hW0 := CyclePilotMarkedSeven.centeredMask_nonzero (M:=M) b B.d B.dn
  have hW2 (x : ZMod (M*N)) : 2*W x≠0 := mul_ne_zero (by decide) (hW0 x)
  have Adecode (x y : ZMod (M*N)) (h : (A x).1=(A y).1) (g : (A x).2=(A y).2) : x=y :=
    hAi (Prod.ext h g)
  have Adecode_neg (x y : ZMod (M*N)) (h : (A x).1= -(A y).1) (g : (A x).2= -(A y).2) : x= -y :=
    hAi ((Prod.ext h g).trans (hAr y).symm)
  have RQclass (x y : ZMod (M*N)) :
      R x≠Q y ∧ R x≠ -Q y := by
    constructor
    · intro h
      have hx := Adecode x y (congrArg (fun z=>z.1.1) h) (congrArg (fun z : (F×ZMod 7)×ZMod M=>z.2) h)
      subst y
      exact two_marker_separate _ (hW0 x) (Or.inl (congrArg (fun z=>z.1.2) h).symm)
    · intro h
      have hx := Adecode_neg x y (congrArg (fun z=>z.1.1) h) (congrArg (fun z : (F×ZMod 7)×ZMod M=>z.2) h)
      have hd : W x= -(2*W y) := congrArg (fun z=>z.1.2) h
      rw [hx,hWr] at hd
      exact two_marker_separate _ (hW0 y) (Or.inr (by simpa using congrArg Neg.neg hd.symm))
  have Ccross (x y : ZMod (M*N)) :
      C x≠R y ∧ C x≠ -R y := by
    obtain ⟨r,a,hra,_,hx⟩ := residueLabel_canonical b hM (rootCos B) (rootReg B) v hr x
    obtain ⟨⟨s,u⟩,rfl⟩ := (blockEquiv M N).surjective y
    let z := centeredHigh b s u
    have hAy : A (blockEquiv M N (s,u))=sineBlock b B.H v s u := sineResidue_block _ _ _ _ _
    have hWy : W (blockEquiv M N (s,u))=B.d z := CyclePilotMarkedSeven.centeredMask_block _ _ _ _
    by_cases h0 : r.val=0
    · constructor
      · intro he
        have hg : B.G a=B.H z := by
          simpa [C,hx,lowLabel,h0,rootCos,R,hAy,sineBlock,z] using congrArg (fun w=>w.1.1) he
        have hc : B.c a=B.d z := by
          simpa [C,hx,lowLabel,h0,rootCos,R,hWy] using congrArg (fun w=>w.1.2) he
        exact B.GH _ _ (Or.inl hg) (Or.inl hc)
      · intro he
        have hg : B.G a= -B.H z := by
          simpa [C,hx,lowLabel,h0,rootCos,R,hAy,sineBlock,z] using congrArg (fun w=>w.1.1) he
        have hc : B.c a= -B.d z := by
          simpa [C,hx,lowLabel,h0,rootCos,R,hWy] using congrArg (fun w=>w.1.2) he
        exact B.GH _ _ (Or.inr hg) (Or.inr hc)
    · constructor
      · intro he
        have hg : B.H a=B.H z := by
          simpa [C,hx,lowLabel,h0,rootReg,R,hAy,sineBlock,z] using congrArg (fun w=>w.1.1) he
        have hc : 2*B.d a=B.d z := by
          simpa [C,hx,lowLabel,h0,rootReg,R,hWy] using congrArg (fun w=>w.1.2) he
        rw [B.Hinj hg] at hc
        exact two_marker_separate _ (B.dn z) (Or.inl hc)
      · intro he
        have hg : B.H a= -B.H z := by
          simpa [C,hx,lowLabel,h0,rootReg,R,hAy,sineBlock,z] using congrArg (fun w=>w.1.1) he
        have hc : 2*B.d a= -B.d z := by
          simpa [C,hx,lowLabel,h0,rootReg,R,hWy] using congrArg (fun w=>w.1.2) he
        rw [B.Hinj (hg.trans (B.Href z).symm),B.dref] at hc
        exact two_marker_separate _ (B.dn z) (Or.inr hc)
  have hcF (p : ℕ) (hp : Nat.Prime p) (hd : p∣N) (a : ZMod N) :
      ∑ l : Fin p,rootCos B (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
    apply Prod.ext
    · simpa [rootCos,Prod.fst_sum,nsmul_eq_mul] using B.Gf p hp hd a
    · simpa [rootCos,Prod.snd_sum,nsmul_eq_mul] using B.cf p hp hd a
  have hrF (p : ℕ) (hp : Nat.Prime p) (hd : p∣N) (a : ZMod N) :
      ∑ l : Fin p,rootReg B (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
    apply Prod.ext
    · simpa [rootReg,Prod.fst_sum,nsmul_eq_mul] using B.Hf p hp hd a
    · simp only [rootReg,Prod.snd_sum,Prod.snd_zero,← mul_sum]
      rw [B.df p hp hd a,mul_zero]
  have hAf (p : ℕ) (hp : Nat.Prime p) (hd : p∣M*N) (a : ZMod (M*N)) :
      ∑ l : Fin p,A (a+(l:ℕ) • (((M*N)/p:ℕ):ZMod (M*N)))=0 :=
    sineResidue_fibre b B.H v p (hcover p hp hd) (B.Hf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) a
  have hWf (p : ℕ) (hp : Nat.Prime p) (hd : p∣M*N) (a : ZMod (M*N)) :
      ∑ l : Fin p,W (a+(l:ℕ) • (((M*N)/p:ℕ):ZMod (M*N)))=0 :=
    CyclePilotMarkedSeven.centeredMask_fibre b B.d p (hcover p hp hd) (B.df p hp (hcover p hp hd)) a
  refine {
    C:=C, S:=S, R:=R, Q:=Q, Cr:=hCr,
    Sr:=fun x=>by simp [S,hAr],
    Ce:=?_, Cn:=CyclePilotMarkedResidue.residueLabel_avoid_neg b hM _ _ _ hr (rootCos_noopp B) (rootReg_noopp B) hu,
    Si:=fun _ _ h=>Adecode _ _ (congrArg (fun z=>z.1.1) h) (congrArg (fun z : (F×ZMod 7)×ZMod M=>z.2) h),
    S0:=by simp [S,show A 0=0 from sineResidue_zero b B.H v B.H0],
    Ri:=fun _ _ h=>Adecode _ _ (congrArg (fun z=>z.1.1) h) (congrArg (fun z : (F×ZMod 7)×ZMod M=>z.2) h),
    Rn:=?_,
    Qi:=fun _ _ h=>Adecode _ _ (congrArg (fun z=>z.1.1) h) (congrArg (fun z : (F×ZMod 7)×ZMod M=>z.2) h),
    Qn:=?_, CS:=fun _ _ h=>hCm _ (congrArg (fun z=>z.1.2) h), CR:=Ccross,
    RS:=fun _ _ h=>hW0 _ (congrArg (fun z=>z.1.2) h), RQ:=RQclass,
    Cf:=fun p hp hd a=> residueLabel_fibre_zero b _ _ _ p (hcover p hp hd)
      (hcF p hp (hcover p hp hd)) (hrF p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) a,
    Sf:=?_, Rf:=?_, Qf:=?_
  }
  · intro a c he
    rcases residueLabel_separates b hM (by omega : b<M) _ _ _ hr (rootCos_inj B)
      (fun _ _ h=>B.Hinj (congrArg Prod.fst h)) hu a c he with h|h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,neg_neg])
  · intro x y h
    have hx := Adecode_neg x y (congrArg (fun z=>z.1.1) h) (congrArg (fun z : (F×ZMod 7)×ZMod M=>z.2) h)
    have hh : W x= -W y := congrArg (fun z=>z.1.2) h
    rw [hx,hWr] at hh
    exact CyclePilotMarkedSeven.mod7_unit_ne_neg _ (hW0 y) hh
  · intro x y h
    have hx := Adecode_neg x y (congrArg (fun z=>z.1.1) h) (congrArg (fun z : (F×ZMod 7)×ZMod M=>z.2) h)
    have hh : 2*W x= -(2*W y) := congrArg (fun z=>z.1.2) h
    rw [hx,hWr] at hh
    exact CyclePilotMarkedSeven.mod7_unit_ne_neg _ (hW2 y) hh
  · intro p hp hd a
    apply Prod.ext
    · apply Prod.ext
      · simpa [S,Prod.fst_sum] using congrArg Prod.fst (hAf p hp hd a)
      · simp [S,Prod.fst_sum,Prod.snd_sum]
    · simpa [S,Prod.snd_sum] using congrArg Prod.snd (hAf p hp hd a)
  · intro p hp hd a
    apply Prod.ext
    · apply Prod.ext
      · simpa [R,Prod.fst_sum] using congrArg Prod.fst (hAf p hp hd a)
      · simpa [R,Prod.fst_sum,Prod.snd_sum] using hWf p hp hd a
    · simpa [R,Prod.snd_sum] using congrArg Prod.snd (hAf p hp hd a)
  · intro p hp hd a
    apply Prod.ext
    · apply Prod.ext
      · simpa [Q,Prod.fst_sum] using congrArg Prod.fst (hAf p hp hd a)
      · simp only [Q,Prod.fst_sum,Prod.snd_sum,Prod.fst_zero,Prod.snd_zero,← mul_sum]
        rw [hWf p hp hd a,mul_zero]
    · simpa [Q,Prod.snd_sum] using congrArg Prod.snd (hAf p hp hd a)
def pack {m : ℕ} [NeZero m] {A : Type*} [AddCommGroup A]
    (B : Rows m A) : CyclePilotDyadicMixedPhysical.Pack 1 m A A where
  toData:=data B
  sector := by intro i hi x; change i≤4 at hi; interval_cases i <;> simp [data,row]
  fibre := fun i hi p hp hd x => row_fibre B p hp hd i hi x
  fibre_reflected := fun i hi p hp hd x =>
    CyclePilotDyadicMixedRegular.reflected_fibre (row B i) p hp hd (row_fibre B p hp hd i hi) x
#print axioms pack
#print axioms lift
end CyclePilotSixteenLift
