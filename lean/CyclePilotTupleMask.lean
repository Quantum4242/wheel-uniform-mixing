import CyclePilotProductMask

/-! Arbitrary finite ordered lists of actual prime axes. Harmonicity
is recursive zero-sum on every coordinate fibre. The reflection
mask construction is independent of the chosen axis ordering. -/
noncomputable section
namespace CyclePilotTuple
open Finset CyclePilotHarmonicMask CyclePilotTriangular CyclePilotProductMask

abbrev PrimeNat := {p : ℕ // p.Prime}
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

def Tuple : List PrimeNat → Type
  | [] => Unit
  | p::ps => ZMod p.val × Tuple ps

def zero : (ps : List PrimeNat) → Tuple ps
  | [] => ()
  | _::ps => (0,zero ps)

def neg : (ps : List PrimeNat) → Tuple ps → Tuple ps
  | [] => id
  | _::ps => fun x => (-x.1, neg ps x.2)

theorem neg_neg (ps : List PrimeNat) : Function.Involutive (neg ps) := by
  induction ps with
  | nil => intro x; rfl
  | cons p ps ih =>
    intro x
    change (-(-x.1),neg ps (neg ps x.2))=x
    rw [_root_.neg_neg,ih]
    exact Prod.mk.eta

theorem neg_zero (ps : List PrimeNat) : neg ps (zero ps)=zero ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (-(0:ZMod p.val),neg ps (zero ps))=(0,zero ps)
    rw [_root_.neg_zero,ih]

def Harmonic {A : Type*} [AddCommMonoid A] :
    (ps : List PrimeNat) → (Tuple ps→A)→Prop
  | [], _ => True
  | p::ps, f => (∀ t : Tuple ps, ∑ a : ZMod p.val,f (a,t)=0) ∧
      ∀ a : ZMod p.val,Harmonic ps (fun t => f (a,t))

theorem harmonic_zero {A : Type*} [AddCommMonoid A] (ps : List PrimeNat) :
    Harmonic ps (fun _ => (0:A)) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨fun _ => by simp,fun _ => ih⟩

theorem harmonic_linear {F : Type*} [Field F] (ps : List PrimeNat)
    (A B : Tuple ps→F) (hA : Harmonic ps A) (hB : Harmonic ps B) (c d : F) :
    Harmonic ps (fun x=>c*A x+d*B x) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,?_⟩
    · intro t
      simp [sum_add_distrib,← mul_sum,hA.1 t,hB.1 t]
    · intro a
      exact ih _ _ (hA.2 a) (hB.2 a)

theorem harmonic_reflect {A : Type*} [AddCommMonoid A] (ps : List PrimeNat)
    (f : Tuple ps→A) (hf : Harmonic ps f) :
    Harmonic ps (fun x=>f (neg ps x)) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,?_⟩
    · intro t
      change (∑ a : ZMod p.val,f (-a,neg ps t))=0
      calc
        _ = ∑ a : ZMod p.val,f (a,neg ps t) := Equiv.sum_comp (Equiv.neg _) _
        _ = 0 := hf.1 _
    · intro a
      exact ih _ (hf.2 (-a))

theorem harmonic_map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (ps : List PrimeNat) (f : Tuple ps→A) (hf : Harmonic ps f) (g : A→+B) :
    Harmonic ps (fun x=>g (f x)) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,?_⟩
    · intro t
      rw [← map_sum,hf.1 t,map_zero]
    · intro a
      exact ih _ (hf.2 a)

/-- The mask pair exists for every finite list of odd prime fields
of size at least five. Exact orientation support, center value,
reflection symmetry and harmonicity are maintained by induction. -/
theorem masks {F : Type*} [Field F] (ps : List PrimeNat)
    (hp : ∀ p∈ps,5≤p.val) (a : F) (ha0 : a≠0) (ha1 : a≠1) :
    ∃ (o : Tuple ps→Bool) (A B : Tuple ps→F),
      o (zero ps)=true ∧ A (zero ps)=1 ∧
      (∀ x,x ≠ zero ps → o (neg ps x)=!(o x)) ∧
      (∀ x,A x≠0 ↔ o x=true) ∧ (∀ x,B x≠0 ↔ o x=false) ∧
      Harmonic ps A ∧ Harmonic ps B := by
  classical
  induction ps with
  | nil =>
    refine ⟨fun _=>true,fun _=>1,fun _=>0,rfl,rfl,?_,?_,?_,trivial,trivial⟩
    · intro x hx
      cases x
      exact False.elim (hx rfl)
    · simp
    · simp
  | cons p ps ih =>
    obtain ⟨o,A,B,ho0,hA0,ho,hA,hB,hAs,hBs⟩ := ih (fun q hq=>hp q (List.mem_cons_of_mem _ hq))
    have hp5 := hp p (List.mem_cons_self ..)
    have hchar : ringChar (ZMod p.val)≠2 := by
      rw [ringChar.eq (ZMod p.val) p.val]
      omega
    obtain ⟨k,e,c,d,he0,hen,hcs,hds,hcn,hdn⟩ := chooseAxis
      (Q := ZMod p.val) hchar (by simpa using hp5) a ha0 ha1
    let o' : Tuple (p::ps)→Bool := fun x=>orient o x.2 (e x.1)
    let A' : Tuple (p::ps)→F := fun x=>plus A B c d x.2 (e x.1)
    let B' : Tuple (p::ps)→F := fun x=>minus A B c d x.2 (e x.1)
    refine ⟨o',A',B',?_,?_,?_,?_,?_,?_,?_⟩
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

/-- One-mask split in the exact shape of the generic G decoder. -/
theorem mask {F : Type*} [Field F] (ps : List PrimeNat)
    (hp : ∀ p∈ps,5≤p.val) (a : F) (ha0 : a≠0) (ha1 : a≠1) :
    ∃ A : Tuple ps→F, A (zero ps)=1 ∧ Harmonic ps A ∧
      ∀ x,x ≠ zero ps → (A x≠0 ∧ A (neg ps x)=0) ∨ (A x=0 ∧ A (neg ps x)≠0) := by
  obtain ⟨o,A,B,_,hA0,ho,hA,_,hAs,_⟩ := masks ps hp a ha0 ha1
  exact ⟨A,hA0,hAs,maskSplit o A (neg ps) (zero ps) ho hA⟩

#print axioms Harmonic
#print axioms harmonic_linear
#print axioms harmonic_reflect
#print axioms harmonic_map
#print axioms masks
#print axioms mask
end CyclePilotTuple
