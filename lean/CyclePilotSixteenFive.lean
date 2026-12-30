import CyclePilotSixteenMixedTuple

noncomputable section
namespace CyclePilotSixteenMixed
open Finset CyclePilotTuple
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
def five : PrimeNat := ⟨5,by decide⟩
local instance : DecidableEq (Tuple [five]) := inferInstanceAs (DecidableEq (ZMod 5×Unit))
def g5 (x : ZMod 5) : ZMod 5 := if x=0 then 4 else if x=1 ∨ x= -1 then 1 else 2
def c5 (x : ZMod 5) : ZMod 7 := if x=0 then 3 else if x=1 ∨ x= -1 then 5 else 4
def d5 (x : ZMod 5) : ZMod 7 := if x=0 then 3 else 1

/-- The exceptional q=5 top needs the negative signs on both pinned
colors. The weighted sum then vanishes, avoiding a separate root15 search. -/
theorem base_five : Nonempty (HarmonicClass [five]) := by
  let G : Tuple [five]→Tuple [five] := fun x=>(g5 x.1,())
  let H : Tuple [five]→Tuple [five] := id
  let c : Tuple [five]→ZMod 7 := fun x=>c5 x.1
  let d : Tuple [five]→ZMod 7 := fun x=>d5 x.1
  refine ⟨{
    G:=G,H:=H,c:=c,d:=d,
    Gref:=?_,Href:=by decide,cref:=by decide,dref:=by decide,Hinj:=fun _ _ h=>h,
    cn:=by decide,dn:=by decide,Geq:=?_,Gopp:=?_,GH:=?_,
    GGcenter:=?_,GHcenter:=?_,
    Gh:=?_,Hh:=?_,ch:=?_,dh:=?_
  }⟩
  · intro x
    exact Prod.ext ((by decide : ∀ x:ZMod 5,g5 (-x)=g5 x) x.1) rfl
  · intro x y he hc
    rcases (by decide : ∀ x y : ZMod 5,g5 x=g5 y→sameClass (c5 x) (c5 y)→x=y ∨ x= -y)
      x.1 y.1 (congrArg Prod.fst he) hc with h|h
    · exact Or.inl (Prod.ext h (Subsingleton.elim (α:=Unit) _ _))
    · exact Or.inr (Prod.ext h (Subsingleton.elim (α:=Unit) _ _))
  · intro x y he
    exact (by decide : ∀ x y : ZMod 5,g5 x= -g5 y→ ¬sameClass (c5 x) (c5 y))
      x.1 y.1 (congrArg Prod.fst he)
  · intro x y he
    exact (by decide : ∀ x y : ZMod 5,g5 x=y ∨ g5 x= -y→ ¬sameClass (c5 x) (d5 y))
      x.1 y.1 (he.imp (congrArg Prod.fst) (congrArg Prod.fst))
  · intro x he
    exact (by decide : ∀ x : ZMod 5,g5 0=(2:ℤ) • g5 x ∨ g5 0=(-2:ℤ) • g5 x→ ¬sameClass (c5 0) (2*c5 x))
      x.1 (he.imp (congrArg Prod.fst) (congrArg Prod.fst))
  · intro x he
    exact (by decide : ∀ x : ZMod 5,g5 0=(2:ℤ) • x ∨ g5 0=(-2:ℤ) • x→ ¬sameClass (c5 0) (2*d5 x))
      x.1 (he.imp (congrArg Prod.fst) (congrArg Prod.fst))
  · exact ⟨fun t=>by cases t; decide,fun _=>trivial⟩
  · exact ⟨fun t=>by cases t; decide,fun _=>trivial⟩
  · exact ⟨fun t=>by cases t; decide,fun _=>trivial⟩
  · exact ⟨fun t=>by cases t; decide,fun _=>trivial⟩

theorem ordinary_list_five_or_more (r : PrimeNat) (lo : List PrimeNat) (hr : 5≤r.val)
    (hlo : ∀p∈lo,5≤p.val) (horder : lo.Pairwise (fun p q=>p.val<q.val))
    (hlt : ∀p∈lo,p.val<r.val) : Nonempty (HarmonicClass (lo++[r])) := by
  by_cases h7 : 7≤r.val
  · exact ordinary_list r lo h7 hlo horder hlt
  · have hv : r.val=5 := by
      have h : r.val=5 ∨ r.val=6 := by omega
      rcases h with h|h
      · exact h
      · have hh := r.property
        rw [h] at hh
        exact False.elim ((by decide : ¬Nat.Prime 6) hh)
    have hr' : r=five := Subtype.ext hv
    have hl : lo=[] := by
      cases lo with
      | nil => rfl
      | cons p ps => have h := hlo p (List.mem_cons_self ..); have h' := hlt p (List.mem_cons_self ..); omega
    rw [hr',hl]
    exact base_five

#print axioms base_five
#print axioms ordinary_list_five_or_more
end CyclePilotSixteenMixed
