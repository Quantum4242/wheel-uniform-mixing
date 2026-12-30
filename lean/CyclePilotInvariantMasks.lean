import CyclePilotTupleMask

/-! A harmonic half-mask pair with an upper involution symmetry.
The checked ordinary lower-axis induction is equivariant verbatim:
both masks retain the symmetry and the exact orientation support. -/
noncomputable section
namespace CyclePilotDuplicateTop
open Finset CyclePilotTuple CyclePilotHarmonicMask CyclePilotTriangular CyclePilotProductMask
variable {F : Type*} [Field F]
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

structure InvariantMasks (ps : List PrimeNat) (σ : Tuple ps→Tuple ps) (F : Type*) [Field F] where
  o : Tuple ps→Bool
  A : Tuple ps→F
  B : Tuple ps→F
  ho0 : o (zero ps)=true
  hA0 : A (zero ps)=1
  ho : ∀x,x≠zero ps → o (neg ps x)= !(o x)
  hAsupp : ∀x,A x≠0 ↔ o x=true
  hBsupp : ∀x,B x≠0 ↔ o x=false
  hAh : Harmonic ps A
  hBh : Harmonic ps B
  hoσ : ∀x,o (σ x)=o x
  hAσ : ∀x,A (σ x)=A x
  hBσ : ∀x,B (σ x)=B x

theorem invariant_masks_extend (p : PrimeNat) (ps : List PrimeNat)
    (σ : Tuple ps→Tuple ps) (D : InvariantMasks ps σ F)
    (hp : 5≤p.val) (a : F) (ha0 : a≠0) (ha1 : a≠1) :
    Nonempty (InvariantMasks (p::ps) (fun x=>(x.1,σ x.2)) F) := by
  classical
  have hchar : ringChar (ZMod p.val)≠2 := by rw [ringChar.eq (ZMod p.val) p.val]; omega
  obtain ⟨k,e,c,d,he0,hen,hcs,hds,hcn,hdn⟩ := chooseAxis
    (Q:=ZMod p.val) hchar (by simpa using hp) a ha0 ha1
  let o' : Tuple (p::ps)→Bool := fun x=>orient D.o x.2 (e x.1)
  let A' : Tuple (p::ps)→F := fun x=>plus D.A D.B c d x.2 (e x.1)
  let B' : Tuple (p::ps)→F := fun x=>minus D.A D.B c d x.2 (e x.1)
  refine ⟨⟨o',A',B',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp [o',zero,he0,orient,D.ho0]
  · simp [A',zero,he0,plus,D.hA0]
  · intro x hx
    rcases x with ⟨b,t⟩
    change orient D.o (neg ps t) (e (-b)) = !(orient D.o t (e b))
    rw [hen]
    apply reflect_orientation D.o (neg ps) (zero ps) D.ho
    intro he
    apply hx
    have ht : t=zero ps := congrArg (fun x : Tuple ps×Axis (k+2)=>x.1) he
    have hb : b=0 := e.injective ((congrArg Prod.snd he).trans he0.symm)
    exact Prod.ext hb ht
  · intro x
    exact (support D.o D.A D.B c d D.hAsupp D.hBsupp hcn hdn x.2 (e x.1)).1
  · intro x
    exact (support D.o D.A D.B c d D.hAsupp D.hBsupp hcn hdn x.2 (e x.1)).2
  · refine ⟨?_,?_⟩
    · intro t
      change (∑ b,plus D.A D.B c d t (e b))=0
      rw [Equiv.sum_comp e]
      exact (newAxis D.A D.B c d hcs hds t).1
    · intro b
      change Harmonic ps (fun t=>plus D.A D.B c d t (e b))
      rcases hb : e b with _|⟨s,i⟩
      · exact D.hAh
      · cases s
        · exact harmonic_zero ps
        · exact harmonic_linear ps D.A D.B D.hAh D.hBh (c i) (d i)
  · refine ⟨?_,?_⟩
    · intro t
      change (∑ b,minus D.A D.B c d t (e b))=0
      rw [Equiv.sum_comp e]
      exact (newAxis D.A D.B c d hcs hds t).2
    · intro b
      change Harmonic ps (fun t=>minus D.A D.B c d t (e b))
      rcases hb : e b with _|⟨s,i⟩
      · exact D.hBh
      · cases s
        · exact harmonic_linear ps D.A D.B D.hAh D.hBh (d i) (c i)
        · exact harmonic_zero ps
  · intro x
    change orient D.o (σ x.2) (e x.1)=orient D.o x.2 (e x.1)
    rcases e x.1 with _|⟨b,i⟩
    · exact D.hoσ x.2
    · rfl
  · intro x
    change plus D.A D.B c d (σ x.2) (e x.1)=plus D.A D.B c d x.2 (e x.1)
    rcases e x.1 with _|⟨b,i⟩
    · exact D.hAσ x.2
    · cases b <;> simp [plus,D.hAσ,D.hBσ]
  · intro x
    change minus D.A D.B c d (σ x.2) (e x.1)=minus D.A D.B c d x.2 (e x.1)
    rcases e x.1 with _|⟨b,i⟩
    · exact D.hBσ x.2
    · cases b <;> simp [minus,D.hAσ,D.hBσ]

#print axioms invariant_masks_extend
end CyclePilotDuplicateTop
