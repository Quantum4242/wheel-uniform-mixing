import CyclePilotTupleLabel

/-! Bridge nested Tuple lists to ordinary dependent coordinate functions.
Only the finite sorted-list wrapper needs to know which prime factors
a graph order has; these equivariance proofs are list-generic. -/
noncomputable section
namespace CyclePilotTuple
open Finset
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

abbrev PrimeFunction := ∀ p : PrimeNat,ZMod p.val

def pack : (ps : List PrimeNat)→PrimeFunction→Tuple ps
  | [], _ => ()
  | p::ps,f => (f p,pack ps f)

def unpack : (ps : List PrimeNat)→Tuple ps→PrimeFunction
  | [], _ => fun _=>0
  | p::ps,x => Function.update (unpack ps x.2) p x.1

theorem pack_congr (ps : List PrimeNat) (f g : PrimeFunction)
    (h : ∀ p∈ps,f p=g p) : pack ps f=pack ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact Prod.ext (h p (List.mem_cons_self ..))
      (ih (fun q hq=>h q (List.mem_cons_of_mem _ hq)))

theorem pack_update_not_mem (ps : List PrimeNat) (f : PrimeFunction)
    (p : PrimeNat) (hp : p∉ps) (a : ZMod p.val) :
    pack ps (Function.update f p a)=pack ps f := by
  apply pack_congr
  intro q hq
  have hne : q≠p := by intro he; exact hp (he ▸ hq)
  exact Function.update_of_ne hne a f

theorem unpack_pack_of_mem (ps : List PrimeNat) (f : PrimeFunction)
    (p : PrimeNat) (hp : p∈ps) : unpack ps (pack ps f) p=f p := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    by_cases h : p=q
    · subst p
      simp [unpack,pack]
    · change Function.update (unpack ps (pack ps f)) q (f q) p=f p
      rw [Function.update_of_ne h]
      exact ih ((List.mem_cons.mp hp).resolve_left h)

theorem pack_unpack (ps : List PrimeNat) (hnd : ps.Nodup) (x : Tuple ps) :
    pack ps (unpack ps x)=x := by
  induction ps with
  | nil => cases x; rfl
  | cons p ps ih =>
    have hn := List.nodup_cons.mp hnd
    change (Function.update (unpack ps x.2) p x.1 p,
      pack ps (Function.update (unpack ps x.2) p x.1))=x
    rw [Function.update_self,pack_update_not_mem ps _ p hn.1,ih hn.2]
    exact Prod.mk.eta

theorem pack_eq_iff_of_mem (ps : List PrimeNat) (f g : PrimeFunction) :
    pack ps f=pack ps g ↔ ∀ p∈ps,f p=g p := by
  constructor
  · intro h p hp
    rw [← unpack_pack_of_mem ps f p hp,h,unpack_pack_of_mem ps g p hp]
  · exact pack_congr ps f g

theorem pack_neg (ps : List PrimeNat) (f : PrimeFunction) :
    pack ps (fun p=> -(f p))=neg ps (pack ps f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (-(f p),pack ps (fun q=> -(f q)))=(-(f p),neg ps (pack ps f))
    rw [ih]

theorem unpack_add (ps : List PrimeNat) (x y : Tuple ps) (p : PrimeNat) :
    unpack ps (x+y) p=unpack ps x p+unpack ps y p := by
  induction ps with
  | nil => simp [unpack]
  | cons q ps ih =>
    by_cases h : p=q
    · subst p
      change Function.update (unpack ps (x.2+y.2)) q (x.1+y.1) q =
        Function.update (unpack ps x.2) q x.1 q +
          Function.update (unpack ps y.2) q y.1 q
      simp
    · change Function.update (unpack ps (x.2+y.2)) q (x.1+y.1) p =
        Function.update (unpack ps x.2) q x.1 p +
          Function.update (unpack ps y.2) q y.1 p
      simp only [Function.update_of_ne h]
      exact ih x.2 y.2

theorem unpack_zero (ps : List PrimeNat) (p : PrimeNat) :
    unpack ps 0 p=0 := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    change Function.update (unpack ps 0) q 0 p=0
    by_cases h : p=q
    · subst p; simp
    · rw [Function.update_of_ne h,ih]

/-- Reverse readout of nested target tuples is an additive map on the
entire dependent coordinate function, even off the prime list. -/
def unpackHom (ps : List PrimeNat) : Tuple ps→+PrimeFunction where
  toFun := unpack ps
  map_zero' := funext (unpack_zero ps)
  map_add' x y := funext (unpack_add ps x y)

theorem unpack_neg (ps : List PrimeNat) (x : Tuple ps) (p : PrimeNat) :
    unpack ps (neg ps x) p= -(unpack ps x p) := by
  induction ps with
  | nil => simp [unpack]
  | cons q ps ih =>
    by_cases h : p=q
    · subst p
      change Function.update (unpack ps (neg ps x.2)) q (-x.1) q =
        -(Function.update (unpack ps x.2) q x.1 q)
      simp
    · change Function.update (unpack ps (neg ps x.2)) q (-x.1) p =
        -(Function.update (unpack ps x.2) q x.1 p)
      simp only [Function.update_of_ne h]
      exact ih x.2

/-- Recursive nested harmonicity implies each actual dependent
coordinate fibre zero whenever the axis occurs in the list. -/
theorem harmonic_update {A : Type*} [AddCommMonoid A]
    (ps : List PrimeNat) (hnd : ps.Nodup) (G : Tuple ps→A) (hf : Harmonic ps G)
    (f : PrimeFunction) (p : PrimeNat) (hp : p∈ps) :
    ∑ a : ZMod p.val,G (pack ps (Function.update f p a))=0 := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases h : p=q
    · subst p
      have he (a : ZMod q.val) : pack (q::ps) (Function.update f q a)=(a,pack ps f) := by
        change (Function.update f q a q,pack ps (Function.update f q a))=_
        rw [Function.update_self,pack_update_not_mem ps f q hnd'.1]
      simp_rw [he]
      exact hf.1 (pack ps f)
    · have hp' : p∈ps := (List.mem_cons.mp hp).resolve_left h
      have he (a : ZMod p.val) : pack (q::ps) (Function.update f p a) =
          (f q,pack ps (Function.update f p a)) := by
        change (Function.update f p a q,pack ps (Function.update f p a))=_
        rw [Function.update_of_ne (Ne.symm h)]
      simp_rw [he]
      exact ih hnd'.2 (fun t=>G (f q,t)) (hf.2 (f q)) hp'

#print axioms pack_congr
#print axioms pack_update_not_mem
#print axioms unpack_pack_of_mem
#print axioms pack_unpack
#print axioms pack_eq_iff_of_mem
#print axioms pack_neg
#print axioms unpackHom
#print axioms unpack_neg
#print axioms harmonic_update
end CyclePilotTuple
