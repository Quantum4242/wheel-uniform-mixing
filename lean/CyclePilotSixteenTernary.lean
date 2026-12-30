import CyclePilotSixteenMixedTuple
import CyclePilotTernaryTupleSame

/-! Ternary lowest-axis repair retaining the signed class requirements
needed for sixteenfold rows, without further center conditions. -/
noncomputable section
namespace CyclePilotSixteenMixed
open Finset CyclePilotTuple CyclePilotTriangular CyclePilotTernaryRepair
set_option allowUnsafeReducibility true in
attribute [local reducible] CyclePilotTuple.three
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

structure Basic (ps : List PrimeNat) where
  G : Tuple ps→Tuple ps
  H : Tuple ps→Tuple ps
  c : Tuple ps→ZMod 7
  d : Tuple ps→ZMod 7
  Gref : ∀ x,G (CyclePilotTuple.neg ps x)=G x
  Href : ∀ x,H (CyclePilotTuple.neg ps x)= -H x
  cref : ∀ x,c (CyclePilotTuple.neg ps x)=c x
  dref : ∀ x,d (CyclePilotTuple.neg ps x)=d x
  Hinj : Function.Injective H
  cn : ∀ x,c x≠0
  dn : ∀ x,d x≠0
  Geq : ∀ x y,G x=G y→sameClass (c x) (c y)→x=y ∨ x=CyclePilotTuple.neg ps y
  Gopp : ∀ x y,G x= -G y → ¬sameClass (c x) (c y)
  GH : ∀ x y,G x=H y ∨ G x= -H y → ¬sameClass (c x) (d y)
  Gh : Harmonic ps G
  Hh : Harmonic ps H
  ch : Harmonic ps c
  dh : Harmonic ps d

def HarmonicClass.basic {ps : List PrimeNat} (B : HarmonicClass ps) : Basic ps := {
  G:=B.G,H:=B.H,c:=B.c,d:=B.d,Gref:=B.Gref,Href:=B.Href,cref:=B.cref,dref:=B.dref,
  Hinj:=B.Hinj,cn:=B.cn,dn:=B.dn,Geq:=B.Geq,Gopp:=B.Gopp,GH:=B.GH,
  Gh:=B.Gh,Hh:=B.Hh,ch:=B.ch,dh:=B.dh }

theorem class_sym {x y : ZMod 7} (h : sameClass x y) : sameClass y x := by
  rcases h with he|he
  · exact Or.inl he.symm
  · exact Or.inr (by rw [he,_root_.neg_neg])

theorem class_scale_same {x y : ZMod 7} {a b : ZMod 3} (hab : a=0 ↔ b=0)
    (h : sameClass (scale3 a x) (scale3 b y)) : sameClass x y := by
  by_cases ha : a=0
  · have hb := hab.mp ha
    rcases h with he|he
    · exact Or.inl (mul_left_cancel₀ (by decide : (-2:ZMod 7)≠0) (by simpa [scale3,ha,hb,zsmul_eq_mul] using he))
    · exact Or.inr (mul_left_cancel₀ (by decide : (-2:ZMod 7)≠0) (by simpa [scale3,ha,hb,zsmul_eq_mul,mul_neg] using he))
  · have hb : b≠0 := fun h=>ha (hab.mpr h)
    simpa [scale3,ha,hb] using h

theorem class_scale_cross {x y : ZMod 7} {a b : ZMod 3} (ha : a=0) (hb : b≠0)
    (h : sameClass (scale3 a x) (scale3 b y)) : sameClass y (2*x) := by
  rcases h with he|he
  · right; simpa [scale3,ha,hb,zsmul_eq_mul,neg_mul] using he.symm
  · left
    have hh := congrArg Neg.neg he
    simpa [scale3,ha,hb,zsmul_eq_mul,neg_mul] using hh.symm

theorem ternary (ps : List PrimeNat) (hps : ∀p∈ps,5≤p.val) (B : HarmonicClass ps) :
    Nonempty (Basic (three::ps)) := by
  classical
  have hcan := negTwo_inj ps (fun p hp=>by have := hps p hp; omega)
  obtain ⟨A,_,hAh,hA⟩ := mask ps hps (2:ZMod 3) (by decide) (by decide)
  obtain ⟨s,hs0,hsn,hsh⟩ := mask_sign ps A hA hAh
  let E := tupleEvenMask (ZMod 3) ps
  have hEn := tupleEvenMask_unit (ZMod 3) (by decide) ps
  have hEh := tupleEvenMask_harmonic (ZMod 3) ps (fun p hp=>by have := hps p hp; omega)
  let G : Tuple (three::ps)→Tuple (three::ps) := fun x=>repair s B.G x.1 x.2
  let H : Tuple (three::ps)→Tuple (three::ps) := fun x=>(x.1*E x.2,scale3 x.1 (B.H x.2))
  let c : Tuple (three::ps)→ZMod 7 := fun x=>scale3 x.1 (B.c x.2)
  let d : Tuple (three::ps)→ZMod 7 := fun x=>scale3 x.1 (B.d x.2)
  have hnon (a : ZMod 3) (z : ZMod 7) (hz : z≠0) : scale3 a z≠0 := by
    by_cases ha : a=0
    · simpa [scale3,ha,zsmul_eq_mul] using mul_ne_zero (by decide : (-2:ZMod 7)≠0) hz
    · simpa [scale3,ha] using hz
  have hdecode {U V : Tuple ps} {a b : ZMod 3} (hab : a=0 ↔ b=0)
      (he : scale3 a U=scale3 b V) : U=V := by
    by_cases ha : a=0
    · exact hcan (by simpa [scale3,ha,hab.mp ha] using he)
    · have hb : b≠0 := fun h=>ha (hab.mpr h)
      simpa [scale3,ha,hb] using he
  have hdecodeNeg {U V : Tuple ps} {a b : ZMod 3} (hab : a=0 ↔ b=0)
      (he : scale3 a U= -scale3 b V) : U= -V := by
    apply hdecode hab
    rwa [show scale3 b (-V)= -scale3 b V from (scale3Hom b).map_neg V]
  refine ⟨{
    G:=G,H:=H,c:=c,d:=d,
    Gref:=?_,Href:=?_,cref:=?_,dref:=?_,Hinj:=?_,
    cn:=fun x=>hnon _ _ (B.cn _),dn:=fun x=>hnon _ _ (B.dn _),
    Geq:=?_,Gopp:=?_,GH:=?_,
    Gh:=?_,Hh:=?_,ch:=?_,dh:=?_
  }⟩
  · intro x
    apply Prod.ext
    · simp [G,repair,CyclePilotTuple.neg,hsn]
    · simp [G,repair,CyclePilotTuple.neg,scale3,B.Gref]
  · intro x
    apply Prod.ext
    · change (-x.1)*E (CyclePilotTuple.neg ps x.2)= -(x.1*E x.2)
      simp [E,tupleEvenMask_reflect,neg_mul]
    · change scale3 (-x.1) (B.H (CyclePilotTuple.neg ps x.2))= -scale3 x.1 (B.H x.2)
      simp [scale3,B.Href,smul_neg]; split_ifs <;> simp
  · intro x; simp [c,CyclePilotTuple.neg,scale3,B.cref]
  · intro x; simp [d,CyclePilotTuple.neg,scale3,B.dref]
  · intro x y he
    have h1 : x.1*E x.2=y.1*E y.2 := congrArg Prod.fst he
    have h2 : scale3 x.1 (B.H x.2)=scale3 y.1 (B.H y.2) := congrArg Prod.snd he
    have hf : x.1=0 ↔ y.1=0 := by
      rw [← show x.1*E x.2=0 ↔ x.1=0 from by simp [mul_eq_zero,show E x.2≠0 from hEn _],h1]
      simp [mul_eq_zero,show E y.2≠0 from hEn _]
    have hy := B.Hinj (hdecode hf h2)
    rw [hy] at h1
    exact Prod.ext (mul_right_cancel₀ (hEn _) h1) hy
  · intro x y he hc
    have h1 : x.1*s x.2=y.1*s y.2 := congrArg Prod.fst he
    have h2 : scale3 x.1 (B.G x.2)=scale3 y.1 (B.G y.2) := congrArg Prod.snd he
    by_cases hx : x.1=0 <;> by_cases hy : y.1=0
    · rcases B.Geq _ _ (hdecode (by simp [hx,hy]) h2) (class_scale_same (by simp [hx,hy]) hc) with h|h
      · exact Or.inl (Prod.ext (hx.trans hy.symm) h)
      · exact Or.inr (Prod.ext (by change x.1= -y.1; simp [hx,hy]) h)
    · have hz := (hs0 y.2).mp ((mul_eq_zero.mp (by simpa [hx] using h1.symm)).resolve_left hy)
      exact False.elim (B.GGcenter x.2 (Or.inr (by simpa [scale3,hx,hy,hz] using h2.symm))
        (by simpa [hz] using class_scale_cross hx hy hc))
    · have hz := (hs0 x.2).mp ((mul_eq_zero.mp (by simpa [hy] using h1)).resolve_left hx)
      exact False.elim (B.GGcenter y.2 (Or.inr (by simpa [scale3,hx,hy,hz] using h2))
        (by simpa [hz] using class_scale_cross hy hx (class_sym hc)))
    · have hg := hdecode (by simp [hx,hy]) h2
      have hm := class_scale_same (by simp [hx,hy]) hc
      have h3 : ∀ a b : ZMod 3,a≠0→b≠0→a=b ∨ a= -b := by decide
      rcases B.Geq _ _ hg hm with h|h
      · by_cases hz : y.2=zero ps
        · rcases h3 _ _ hx hy with hv|hv
          · exact Or.inl (Prod.ext hv h)
          · exact Or.inr (Prod.ext hv (by change x.2=CyclePilotTuple.neg ps y.2; rw [h,hz,CyclePilotTuple.neg_zero]))
        · rw [h] at h1
          exact Or.inl (Prod.ext (mul_right_cancel₀ (fun he=>hz ((hs0 _).mp he)) h1) h)
      · by_cases hz : y.2=zero ps
        · rcases h3 _ _ hx hy with hv|hv
          · exact Or.inl (Prod.ext hv (by rw [h,hz,CyclePilotTuple.neg_zero]))
          · exact Or.inr (Prod.ext hv h)
        · have hv : (-x.1)*s y.2=y.1*s y.2 := by simpa [h,hsn,neg_mul,mul_neg] using h1
          have hv' := mul_right_cancel₀ (fun he=>hz ((hs0 _).mp he)) hv
          exact Or.inr (Prod.ext (by change x.1= -y.1; simpa using congrArg Neg.neg hv') h)
  · intro x y he hc
    have h1 : x.1*s x.2= -(y.1*s y.2) := congrArg Prod.fst he
    have h2 : scale3 x.1 (B.G x.2)= -scale3 y.1 (B.G y.2) := congrArg Prod.snd he
    by_cases hx : x.1=0 <;> by_cases hy : y.1=0
    · exact B.Gopp _ _ (hdecodeNeg (by simp [hx,hy]) h2) (class_scale_same (by simp [hx,hy]) hc)
    · have hz := (hs0 y.2).mp ((mul_eq_zero.mp (by simpa [hx] using congrArg Neg.neg h1.symm)).resolve_left hy)
      have hh : B.G (zero ps)=(2:ℤ) • B.G x.2 := by
        simpa [scale3,hx,hy,hz] using congrArg Neg.neg h2.symm
      exact B.GGcenter x.2 (Or.inl hh) (by simpa [hz] using class_scale_cross hx hy hc)
    · have hz := (hs0 x.2).mp ((mul_eq_zero.mp (by simpa [hy] using h1)).resolve_left hx)
      have hh : B.G (zero ps)=(2:ℤ) • B.G y.2 := by
        simpa [scale3,hx,hy,hz] using h2
      exact B.GGcenter y.2 (Or.inl hh) (by simpa [hz] using class_scale_cross hy hx (class_sym hc))
    · exact B.Gopp _ _ (hdecodeNeg (by simp [hx,hy]) h2) (class_scale_same (by simp [hx,hy]) hc)
  · intro x y he hc
    have hg : G x=(H y) ∨ G x= -(H y) := he
    rcases hg with he|he
    · have h1 : x.1*s x.2=y.1*E y.2 := congrArg Prod.fst he
      have h2 : scale3 x.1 (B.G x.2)=scale3 y.1 (B.H y.2) := congrArg Prod.snd he
      by_cases hx : x.1=0 <;> by_cases hy : y.1=0
      · exact B.GH _ _ (Or.inl (hdecode (by simp [hx,hy]) h2)) (class_scale_same (by simp [hx,hy]) hc)
      · exact hy ((mul_eq_zero.mp (by simpa [hx] using h1.symm)).resolve_right (hEn _))
      · have hz := (hs0 x.2).mp ((mul_eq_zero.mp (by simpa [hy] using h1)).resolve_left hx)
        exact B.GHcenter _ (Or.inr (by simpa [scale3,hx,hy,hz] using h2))
          (by simpa [hz] using class_scale_cross hy hx (class_sym hc))
      · exact B.GH _ _ (Or.inl (hdecode (by simp [hx,hy]) h2)) (class_scale_same (by simp [hx,hy]) hc)
    · have h1 : x.1*s x.2= -(y.1*E y.2) := congrArg Prod.fst he
      have h2 : scale3 x.1 (B.G x.2)= -scale3 y.1 (B.H y.2) := congrArg Prod.snd he
      by_cases hx : x.1=0 <;> by_cases hy : y.1=0
      · exact B.GH _ _ (Or.inr (hdecodeNeg (by simp [hx,hy]) h2)) (class_scale_same (by simp [hx,hy]) hc)
      · exact hy ((mul_eq_zero.mp (by simpa [hx] using congrArg Neg.neg h1.symm)).resolve_right (hEn _))
      · have hz := (hs0 x.2).mp ((mul_eq_zero.mp (by simpa [hy] using h1)).resolve_left hx)
        exact B.GHcenter _ (Or.inl (by simpa [scale3,hx,hy,hz] using h2))
          (by simpa [hz] using class_scale_cross hy hx (class_sym hc))
      · exact B.GH _ _ (Or.inr (hdecodeNeg (by simp [hx,hy]) h2)) (class_scale_same (by simp [hx,hy]) hc)
  · refine ⟨?_,?_⟩
    · intro x
      apply Prod.ext
      · change (∑ a : ZMod 3,(a*s x,scale3 a (B.G x))).1=0
        rw [Prod.fst_sum,← sum_mul,axis_sum_odd three (by decide),zero_mul]
      · change (∑ a : ZMod 3,(a*s x,scale3 a (B.G x))).2=0
        rw [Prod.snd_sum]; exact scale3_sum (B.G x)
    · intro a
      apply harmonic_pair
      · simpa [G,repair] using harmonic_linear ps s (fun _=>0) hsh (harmonic_zero ps) a 0
      · exact harmonic_map ps B.G B.Gh (scale3Hom a)
  · refine ⟨?_,?_⟩
    · intro x
      apply Prod.ext
      · change (∑ a : ZMod 3,(a*E x,scale3 a (B.H x))).1=0
        rw [Prod.fst_sum,← sum_mul,axis_sum_odd three (by decide),zero_mul]
      · change (∑ a : ZMod 3,(a*E x,scale3 a (B.H x))).2=0
        rw [Prod.snd_sum]; exact scale3_sum (B.H x)
    · intro a
      apply harmonic_pair
      · simpa [H] using harmonic_linear ps E (fun _=>0) hEh (harmonic_zero ps) a 0
      · exact harmonic_map ps B.H B.Hh (scale3Hom a)
  · exact ⟨fun x=>scale3_sum (B.c x),fun a=>harmonic_map ps B.c B.ch (scale3Hom a)⟩
  · exact ⟨fun x=>scale3_sum (B.d x),fun a=>harmonic_map ps B.d B.dh (scale3Hom a)⟩
#print axioms ternary
end CyclePilotSixteenMixed
