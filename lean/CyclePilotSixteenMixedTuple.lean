import CyclePilotSixteenClassCore

/-! Concrete arbitrary ordered prime tuple, with all four maps harmonic. -/
noncomputable section
namespace CyclePilotSixteenMixed
open Finset CyclePilotTuple CyclePilotTriangular CyclePilotEvenRoot CyclePilotSixteenCentral
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

structure HarmonicClass (ps : List PrimeNat) extends
    ClassLabels (Tuple ps) (Tuple ps) (CyclePilotTuple.neg ps) (zero ps) where
  Gh : Harmonic ps G
  Hh : Harmonic ps H
  ch : Harmonic ps c
  dh : Harmonic ps d

theorem base (q : PrimeNat) (hq7 : 7≤q.val) : Nonempty (HarmonicClass [q]) := by
  classical
  rcases q with ⟨q,hq⟩
  change 7≤q at hq7
  obtain ⟨h,hh⟩ := hq.odd_of_ne_two (by omega)
  subst q
  let r : PrimeNat := ⟨2*h+1,hq⟩
  have hh3 : 3≤h := by omega
  obtain ⟨C,d,hCr,hdr,hCs,hds,hCn,hCe,hCo,hCc,hCh⟩ := top_exists hq hh3
  let G : Tuple [r]→Tuple [r] := fun x=>(C x.1,())
  let H : Tuple [r]→Tuple [r] := id
  let c : Tuple [r]→ZMod 7 := fun x=>d x.1
  let d' : Tuple [r]→ZMod 7 := fun x=>W x.1
  have hWn (x : ZMod (2*h+1)) : W x≠0 := by
    obtain ⟨k,hk|hk⟩ := evenPrimeMask_signed x
    · unfold W; rw [hk,Int.cast_pow]; simpa using pow_ne_zero k (by decide : (2:ZMod 7)≠0)
    · unfold W; rw [hk,Int.cast_neg,Int.cast_pow]; simpa using pow_ne_zero k (by decide : (2:ZMod 7)≠0)
  refine ⟨{
    G := G, H := H, c := c, d := d',
    Gref := ?_, Href := ?_, cref := ?_, dref := ?_, Hinj := fun _ _ h=>h,
    cn := fun x=>(by decide : ∀ a:ZMod 7,Allowed a→a≠0) _ (hCn x.1).2,
    dn := fun x=>hWn x.1,
    Geq := ?_, Gopp := ?_, GH := ?_, GGcenter := ?_, GHcenter := ?_,
    Gh := ?_, Hh := ?_, ch := ?_, dh := ?_
  }⟩
  · intro x
    exact Prod.ext (hCr x.1) rfl
  · intro x
    exact tuple_neg_eq _ x
  · intro x
    exact hdr x.1
  · intro x
    change ((evenPrimeMask (-x.1):ℤ):ZMod 7)=((evenPrimeMask x.1:ℤ):ZMod 7)
    rw [evenPrimeMask_reflect]
  · intro x y he hcl
    rcases hCe _ _ (congrArg Prod.fst he) hcl with h|h
    · exact Or.inl (Prod.ext h (Subsingleton.elim (α:=Unit) _ _))
    · exact Or.inr (Prod.ext h (Subsingleton.elim (α:=Unit) _ _))
  · intro x y he hcl
    exact hCo _ _ (congrArg Prod.fst he) hcl
  · intro x y he hcl
    have hy : y.1≠0 := by
      intro hy
      rcases he with he|he
      · have hh : C x.1=y.1 := congrArg Prod.fst he
        exact (hCn x.1).1 (hh.trans hy)
      · have hh : C x.1= -y.1 := congrArg Prod.fst he
        rw [hy,_root_.neg_zero] at hh
        exact (hCn x.1).1 hh
    exact (by decide : ∀ x y : ZMod 7,Allowed x → (y=1 ∨ y=-1) → ¬sameClass x y) _ _
      (hCn x.1).2 (W_nonzero_digit _ hy) hcl
  · intro x he hcl
    apply hCc x.1 _ hcl
    rcases he with he|he
    · have hh : C 0=(2:ℤ) • C x.1 := congrArg Prod.fst he
      exact Or.inl (by simpa [zsmul_eq_mul] using hh)
    · have hh : C 0=(-2:ℤ) • C x.1 := congrArg Prod.fst he
      exact Or.inr (by simpa [zsmul_eq_mul] using hh)
  · intro x he hcl
    apply hCh x.1 _ hcl
    rcases he with he|he
    · have hh : C 0=(2:ℤ) • x.1 := congrArg Prod.fst he
      exact Or.inl (by simpa [zsmul_eq_mul] using hh)
    · have hh : C 0=(-2:ℤ) • x.1 := congrArg Prod.fst he
      exact Or.inr (by simpa [zsmul_eq_mul] using hh)
  · refine ⟨?_,fun _=>trivial⟩
    intro t
    change (∑ a : ZMod (2*h+1),(C a,()))=0
    apply Prod.ext
    · rw [Prod.fst_sum,Prod.fst_zero]; exact hCs
    · exact Subsingleton.elim (α:=Unit) _ _
  · refine ⟨?_,fun _=>trivial⟩
    intro t
    change (∑ a : ZMod (2*h+1),(a,t))=0
    apply Prod.ext
    · rw [Prod.fst_sum,Prod.fst_zero]
      exact axis_sum_odd r (by change 3≤2*h+1; omega)
    · exact Subsingleton.elim (α:=Unit) _ _
  · exact ⟨fun _=>hds,fun _=>trivial⟩
  · refine ⟨?_,fun _=>trivial⟩
    intro t
    have hs := congrArg (fun z : ℤ=>(z:ZMod 7))
      (evenPrimeMask_sum (p:=2*h+1) (by omega) (show Odd (2*h+1) from ⟨h,by ring⟩))
    simpa [d',W,Int.cast_sum] using hs

/-- Add an ordinary lowest prime (at least 5). No prime-gap assumption. -/
theorem ordinary (p : PrimeNat) (ps : List PrimeNat) (hp : 5≤p.val)
    (hps : ∀q∈ps,5≤q.val) (hlt : ∀q∈ps,p.val<q.val)
    (B : HarmonicClass ps) : Nonempty (HarmonicClass (p::ps)) := by
  classical
  have hchar : ringChar (ZMod p.val)≠2 := by rw [ringChar.eq (ZMod p.val) p.val]; omega
  obtain ⟨c,hc0,_,hcn⟩ := CyclePilotNonsquare.chooseC (K := ZMod p.val) hchar (by simpa using hp)
  have hc1 : c≠1 := by intro he; subst c; exact hcn IsSquare.one
  obtain ⟨A,hA0,hAh,hA⟩ := mask ps hps c hc0 hc1
  obtain ⟨P,hPi,hP0,hPs,hPpair0,hPpair⟩ := CyclePilotNonsquare.existsPermutation (K:=ZMod p.val)
    hchar (by simpa using hp)
  let LG := lower P A (CyclePilotTuple.neg ps)
  have hLG0 := zero_flag P A (CyclePilotTuple.neg ps) (zero ps) (neg_zero ps) hA0 hA hPi.1 hP0 hPpair0
  have hLGref := lower_reflect P A (CyclePilotTuple.neg ps) (neg_neg ps)
  have hLGsep := lower_same P A (CyclePilotTuple.neg ps) (zero ps) (neg_zero ps) hA0 hA hPi.1 hPpair
  let E := tupleEvenMask (ZMod p.val) ps
  have h2 : (2:ZMod p.val)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p.val).1 (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have hEn : ∀x,E x≠0 := tupleEvenMask_unit _ h2 ps
  have hEh : Harmonic ps E := tupleEvenMask_harmonic _ _ (fun q hq=>by have := hps q hq; omega)
  let LH : ZMod p.val→Tuple ps→ZMod p.val := fun a x=>a*E x
  have hLH0 (a : ZMod p.val) (x : Tuple ps) : LH a x=0 ↔ a=0 := by simp [LH,mul_eq_zero,hEn]
  have hLHref (a : ZMod p.val) (x : Tuple ps) : LH (-a) (CyclePilotTuple.neg ps x)= -LH a x := by
    change -a*E (CyclePilotTuple.neg ps x)= -(a*E x)
    rw [show E (CyclePilotTuple.neg ps x)=E x from tupleEvenMask_reflect _ _ _,neg_mul]
  have hLHsep (a b : ZMod p.val) (x : Tuple ps) (he : LH a x=LH b x) : a=b := mul_right_cancel₀ (hEn x) he
  have hcoeff : ∀q∈ps,(Fintype.card (ZMod p.val):ZMod q.val)≠1 := by
    intro q hq
    rw [ZMod.card]
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (hlt q hq),
      Nat.mod_eq_of_lt (by have := hps q hq; omega : 1<q.val)] at hv
    omega
  -- Transport the generic W zero-flag class lemma instead of recounting signs.
  have hodd := p.property.odd_of_ne_two (by omega)
  have hpodd : p.val=2*((p.val-1)/2)+1 := by obtain ⟨k,hk⟩ := hodd; omega
  let e : ZMod p.val ≃+* ZMod (2*((p.val-1)/2)+1) := ZMod.ringEquivCongr hpodd
  let w' : ZMod p.val→ZMod 7 := fun a=>W (e a)
  have hwn (a : ZMod p.val) : w' a≠0 := by
    obtain ⟨k,hk|hk⟩ := evenPrimeMask_signed (e a)
    · unfold w' W; rw [hk,Int.cast_pow]; simpa using pow_ne_zero k (by decide : (2:ZMod 7)≠0)
    · unfold w' W; rw [hk,Int.cast_neg,Int.cast_pow]; simpa using pow_ne_zero k (by decide : (2:ZMod 7)≠0)
  have hwf (a b : ZMod p.val) (he : a=0 ↔ b=0) : sameClass (w' a) (w' b) := by
    apply W_class
    constructor
    · intro ha
      have ha' := e.injective (ha.trans e.map_zero.symm)
      rw [he.mp ha',e.map_zero]
    · intro hb
      have hb' := e.injective (hb.trans e.map_zero.symm)
      rw [he.mpr hb',e.map_zero]
  have hwr (a : ZMod p.val) : w' (-a)=w' a := by
    change ((evenPrimeMask (e (-a)):ℤ):ZMod 7)=((evenPrimeMask (e a):ℤ):ZMod 7)
    rw [e.map_neg,evenPrimeMask_reflect]
  have hws : ∑ a,w' a=0 := by
    change (∑ a,W (e.toEquiv a))=0
    rw [Equiv.sum_comp e.toEquiv]
    have hs := congrArg (fun z : ℤ=>(z:ZMod 7))
      (evenPrimeMask_sum (p:=2*((p.val-1)/2)+1) (by omega) ⟨(p.val-1)/2,by omega⟩)
    simpa [W,Int.cast_sum] using hs
  let D := extend B.toClassLabels (neg_neg ps) (neg_zero ps) LG LH hLG0 hLH0 hLGref hLHref hLGsep hLHsep
    (fun a=>scaleHom a ps) (fun a=>scale_inj a _ hcoeff) (fun a b he=>by ext x; exact congrFun (scale_flag a b _ he) x)
    w' hwn hwf hwr h2
  refine ⟨{
    toClassLabels := D
    Gh := ?_, Hh := ?_, ch := ?_, dh := ?_
  }⟩
  · refine ⟨?_,?_⟩
    · intro x
      change (∑ a : ZMod p.val,(LG a x,scaleTuple a ps (B.G x)))=0
      apply Prod.ext
      · rw [Prod.fst_sum,Prod.fst_zero]
        exact lower_harmonic_low P A (CyclePilotTuple.neg ps) hPs x
      · rw [Prod.snd_sum,Prod.snd_zero]
        exact scale_sum _ _
    · intro a
      apply harmonic_pair
      · exact harmonic_linear _ A (fun x=>A (CyclePilotTuple.neg ps x)) hAh (harmonic_reflect _ A hAh) (P a) (P (-a))
      · exact harmonic_map _ B.G B.Gh (scaleHom a ps)
  · refine ⟨?_,?_⟩
    · intro x
      change (∑ a : ZMod p.val,(a*E x,scaleTuple a ps (B.H x)))=0
      apply Prod.ext
      · rw [Prod.fst_sum,Prod.fst_zero,← sum_mul,axis_sum_odd p (by omega),zero_mul]
      · rw [Prod.snd_sum,Prod.snd_zero]
        exact scale_sum _ _
    · intro a
      apply harmonic_pair
      · simpa using harmonic_linear _ E E hEh hEh a 0
      · exact harmonic_map _ B.H B.Hh (scaleHom a ps)
  · refine ⟨?_,?_⟩
    · intro x
      change (∑ a : ZMod p.val,w' a*B.c x)=0
      rw [← sum_mul,hws,zero_mul]
    · intro a
      change Harmonic ps (fun x=>w' a*B.c x)
      simpa using harmonic_linear _ B.c B.c B.ch B.ch (w' a) 0
  · refine ⟨?_,?_⟩
    · intro x
      change (∑ a : ZMod p.val,w' a*B.d x)=0
      rw [← sum_mul,hws,zero_mul]
    · intro a
      change Harmonic ps (fun x=>w' a*B.d x)
      simpa using harmonic_linear _ B.d B.d B.dh B.dh (w' a) 0

theorem ordinary_list (r : PrimeNat) (lo : List PrimeNat) (hr : 7≤r.val)
    (hlo : ∀ p∈lo,5≤p.val) (horder : lo.Pairwise (fun p q=>p.val<q.val))
    (hlt : ∀p∈lo,p.val<r.val) :
    Nonempty (HarmonicClass (lo++[r])) := by
  induction lo with
  | nil => exact base r hr
  | cons p lo ih =>
    have hp := hlo p (List.mem_cons_self ..)
    have ho := List.pairwise_cons.mp horder
    obtain ⟨B⟩ := ih (fun q hq=>hlo q (List.mem_cons_of_mem _ hq)) ho.2 (fun q hq=>hlt q (List.mem_cons_of_mem _ hq))
    have hall : ∀q∈lo++[r],5≤q.val := by
      intro q hq
      rcases List.mem_append.mp hq with h|h
      · exact hlo q (List.mem_cons_of_mem _ h)
      · simp only [List.mem_singleton] at h
        subst q
        omega
    have hl : ∀q∈lo++[r],p.val<q.val := by
      intro q hq
      rcases List.mem_append.mp hq with h|h
      · exact ho.1 q h
      · simp only [List.mem_singleton] at h
        subst q
        exact hlt p (List.mem_cons_self ..)
    exact ordinary p _ hp hall hl B

#print axioms base
#print axioms ordinary
#print axioms ordinary_list
end CyclePilotSixteenMixed
