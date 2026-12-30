import CyclePilotDuplicateMaskSeed
import CyclePilotCoarseTriangular
import CyclePilotDuplicateTernaryTop

/-! An upper label carries precisely one extra symmetry. Its independent
marker separates that symmetry and both possible ternary-center collisions. -/
noncomputable section
namespace CyclePilotDuplicateTop
open Finset CyclePilotTuple CyclePilotPrimePowerPhysical CyclePilotEightfoldNarrow
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

structure Marked (ps : List PrimeNat) where
  σ : Tuple ps→Tuple ps
  G : Tuple ps→Tuple ps
  W : Tuple ps→ZMod 3
  inv : Function.Involutive σ
  fixZero : σ (zero ps)=zero ps
  comm : ∀x,neg ps (σ x)=σ (neg ps x)
  masks : ∀ p : PrimeNat, 5≤p.val → Nonempty (InvariantMasks ps σ (ZMod p.val))
  main : Harmonic ps G
  marker : Harmonic ps W
  neverZero : ∀x,W x≠0
  symm : ∀x,W (neg ps x)=W x
  separates : ∀x,σ x≠x → W (σ x)≠W x
  coarse : ∀x y,G x=G y ↔ x=y ∨ x=neg ps y ∨ x=σ y ∨ x=neg ps (σ y)
  noOpp : ∀x y,G x≠ -G y
  avoidMinus : ∀ x,G (zero ps)=(-2:ℤ) • G x → W (zero ps)≠W x
  avoidPlus : ∀ x,G (zero ps)=(2:ℤ) • G x → W (zero ps)≠ -W x

theorem Marked.decode {ps : List PrimeNat} (D : Marked ps) (x y : Tuple ps) :
    (D.G x,D.W x)=(D.G y,D.W y) ↔ x=y ∨ x=neg ps y :=
  coarse_marker_separates (neg ps) D.σ D.G D.W D.coarse D.symm D.separates x y

theorem two_ne (p : PrimeNat) (hp : 5≤p.val) : (2:ZMod p.val)≠0 ∧ (2:ZMod p.val)≠1 := by
  constructor
  · intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p.val).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  · intro he
    exact one_ne_zero (show (1:ZMod p.val)=0 by linear_combination he)

theorem marked_base (q : PrimeNat) (hq : 11≤q.val) : Nonempty (Marked [q]) := by
  classical
  rcases q with ⟨q,hq'⟩
  change 11≤q at hq
  obtain ⟨h,rfl⟩ := hq'.odd_of_ne_two (by omega)
  let : Fact (Nat.Prime (2*h+1)) := ⟨hq'⟩
  have hh : 5≤h := by omega
  obtain ⟨g,hgs,hg0,hge,hgn,hga⟩ := coarse_top h hh
  let c : ZMod (2*h+1) := (h:ℕ)
  have hc : representative c=h := rep_small h le_rfl
  let t : ZMod 3 := if g 0=(-2:ℤ) • g c then -1 else 1
  have ht : t≠0 := by unfold t; split_ifs <;> decide
  obtain ⟨w,hws,hwn,hwr,hw0,hw1,hw2,hwh⟩ := marker_exists h hh t ht
  have last (x : ZMod (2*h+1)) (hx : representative x=h) : g x=g c := by
    rcases representative_eq_reflect_pair x c (hx.trans hc.symm) with he|he
    · exact (hge _ _).mpr (Or.inl he)
    · exact (hge _ _).mpr (Or.inr (Or.inl he))
  have sep (x : ZMod (2*h+1)) (hx : sigma x≠x) : w (sigma x)≠w x := by
    have hs : representative x=1 ∨ representative x=2 := by
      have a : representative (1:ZMod (2*h+1))=1 := rep_small 1 (by omega)
      have b : representative (2:ZMod (2*h+1))=2 := rep_small 2 (by omega)
      by_contra! hn
      exact hx (sigma_fixed_else x (by rintro rfl; exact hn.1 a) (by rintro rfl; exact hn.2 b)
        (fun he=>hn.1 (by rw [he,rep_neg,a])) (fun he=>hn.2 (by rw [he,rep_neg,b])))
    rcases hs with H|H
    · rw [hw2 _ (by rw [representative_sigma h hh,H]; decide),hw1 x H]; decide
    · rw [hw1 _ (by rw [representative_sigma h hh,H]; decide),hw2 x H]; decide
  refine ⟨⟨swapTop h,fun x=>(g x.1,()),fun x=>w x.1,?_,?_,?_,?_,?_,
    ⟨fun _=>hws,fun _=>trivial⟩,fun x=>hwn _,fun x=>hwr _,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨x,⟨⟩⟩
    exact Prod.ext (sigma_inv h hh x) rfl
  · exact Prod.ext (sigma_zero h hh) rfl
  · exact fun x=>Prod.ext (sigma_reflect h hh x.1).symm rfl
  · intro p hp
    exact mask_seed h hh 2 (two_ne p hp).1 (two_ne p hp).2
  · refine ⟨fun t=>?_,fun _=>trivial⟩
    change (∑ x : ZMod (2*h+1),(g x,()) : ZMod (2*h+1)×Unit)=0
    apply Prod.ext
    · simpa only [Prod.fst_sum,Prod.fst_zero] using hgs
    · exact Subsingleton.elim _ _
  · rintro ⟨x,⟨⟩⟩ hx
    exact sep x (fun he=>hx (Prod.ext he rfl))
  · rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
    change ((g x,()):ZMod (2*h+1)×Unit)=(g y,()) ↔
      (x,())=(y,()) ∨ (x,())=(-y,()) ∨ (x,())=(sigma y,()) ∨ (x,())=(-sigma y,())
    simpa only [Prod.mk.injEq,and_true] using hge x y
  · exact fun x y he=>hgn x.1 y.1 (congrArg Prod.fst he)
  · rintro ⟨x,⟨⟩⟩ he
    have hp : g 0=(-2:ℤ) • g x := congrArg Prod.fst he
    have hx := hga x (Or.inr hp)
    rw [last x hx] at hp
    change w 0≠w x
    rw [hw0,hwh x hx,show t= -1 from ite_eq_left hp]
    decide
  · rintro ⟨x,⟨⟩⟩ he
    have hp : g 0=(2:ℤ) • g x := congrArg Prod.fst he
    have hx := hga x (Or.inl hp)
    rw [last x hx] at hp
    have hn : g 0≠(-2:ℤ) • g c := by
      intro e
      apply hgn 0 0
      exact e.trans ((neg_smul (2:ℤ) (g c)).trans (congrArg Neg.neg hp.symm))
    change w 0≠ -w x
    rw [hw0,hwh x hx,show t=1 from ite_eq_right hn]
    decide

#print axioms Marked.decode
#print axioms marked_base
end CyclePilotDuplicateTop
