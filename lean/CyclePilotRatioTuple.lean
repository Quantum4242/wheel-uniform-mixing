import CyclePilotRatioMask

/-! Iterated ratio-balanced masks for arbitrary prime tuples. -/
noncomputable section
namespace CyclePilotRatioTuple
open Finset CyclePilotTuple CyclePilotHarmonicMask CyclePilotTriangular CyclePilotProductMask CyclePilotRatioMask
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
theorem ratio_masks {F : Type*} [Field F] (ps : List PrimeNat)
    (hp : ∀ p∈ps,5≤p.val) (r : F) (hr0 : r≠0) (hr1 : r≠1) (hrn : r≠-1) :
    ∃ (o : Tuple ps→Bool) (A B : Tuple ps→F),
      o (zero ps)=true ∧ A (zero ps)=1 ∧
      (∀ x,x ≠ zero ps → o (neg ps x)=!(o x)) ∧
      (∀ x,A x≠0 ↔ o x=true) ∧ (∀ x,B x≠0 ↔ o x=false) ∧
      Harmonic ps A ∧ Harmonic ps B ∧
      (∀ x,x≠zero ps → B (neg ps x)=r*A x ∨ B (neg ps x)=r⁻¹*A x) := by
  classical
  induction ps with
  | nil =>
    refine ⟨fun _=>true,fun _=>1,fun _=>0,rfl,rfl,?_,?_,?_,trivial,trivial,?_⟩
    · intro x hx
      cases x
      exact False.elim (hx rfl)
    · simp
    · simp
    · intro x hx; cases x; exact False.elim (hx rfl)
  | cons p ps ih =>
    obtain ⟨o,A,B,ho0,hA0,ho,hA,hB,hAs,hBs,hR⟩ := ih (fun q hq=>hp q (List.mem_cons_of_mem _ hq))
    have hp5 := hp p (List.mem_cons_self ..)
    have hchar : ringChar (ZMod p.val)≠2 := by
      rw [ringChar.eq (ZMod p.val) p.val]
      omega
    obtain ⟨k,e,_,_,he0,hen,_,_,_,_⟩ := chooseAxis
      (Q := ZMod p.val) hchar (by simpa using hp5) r hr0 hr1
    obtain ⟨c,d,hcs,hds,hcn,hdn,hcd⟩ := coefficient_pair k r hr0 hr1 hrn
    let o' : Tuple (p::ps)→Bool := fun x=>orient o x.2 (e x.1)
    let A' : Tuple (p::ps)→F := fun x=>plus A B c d x.2 (e x.1)
    let B' : Tuple (p::ps)→F := fun x=>minus A B c d x.2 (e x.1)
    refine ⟨o',A',B',?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [o',zero,he0,orient,ho0]
    · simp [A',zero,he0,plus,hA0]
    · intro x hx
      rcases x with ⟨b,t⟩
      change orient o (neg ps t) (e (-b)) = !(orient o t (e b))
      rw [hen]
      apply reflect_orientation o (neg ps) (zero ps) ho
      intro he
      apply hx
      have ht : t=zero ps := congrArg (fun x : Tuple ps×Axis (k+2)=>x.1) he
      have hb : b=0 := e.injective ((congrArg Prod.snd he).trans he0.symm)
      exact Prod.ext hb ht
    · intro x
      exact (support o A B c d hA hB hcn hdn x.2 (e x.1)).1
    · intro x
      exact (support o A B c d hA hB hcn hdn x.2 (e x.1)).2
    · refine ⟨?_,?_⟩
      · intro t
        change (∑ b,plus A B c d t (e b))=0
        rw [Equiv.sum_comp e]
        exact (newAxis A B c d hcs hds t).1
      · intro b
        change Harmonic ps (fun t=>plus A B c d t (e b))
        rcases hb : e b with _|⟨s,i⟩
        · exact hAs
        · cases s
          · exact harmonic_zero ps
          · exact harmonic_linear ps A B hAs hBs (c i) (d i)
    · refine ⟨?_,?_⟩
      · intro t
        change (∑ b,minus A B c d t (e b))=0
        rw [Equiv.sum_comp e]
        exact (newAxis A B c d hcs hds t).2
      · intro b
        change Harmonic ps (fun t=>minus A B c d t (e b))
        rcases hb : e b with _|⟨s,i⟩
        · exact hBs
        · cases s
          · exact harmonic_linear ps A B hAs hBs (d i) (c i)
          · exact harmonic_zero ps

    · intro x hx
      rcases x with ⟨b,t⟩
      change minus A B c d (neg ps t) (e (-b))=r*plus A B c d t (e b) ∨
        minus A B c d (neg ps t) (e (-b))=r⁻¹*plus A B c d t (e b)
      rw [hen]
      apply ratio_extend o A B (neg ps) (zero ps) (neg_neg ps) (neg_zero ps) ho0 ho hA hB r hr0 c d hcd hR
      intro he
      apply hx
      have ht : t=zero ps := congrArg (fun x : Tuple ps×Axis (k+2)=>x.1) he
      have hb : b=0 := e.injective ((congrArg Prod.snd he).trans he0.symm)
      exact Prod.ext hb ht

#print axioms ratio_masks
end CyclePilotRatioTuple
