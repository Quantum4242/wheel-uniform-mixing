import CyclePilotEvenPrimeMask
import CyclePilotCoordinateTuple
import CyclePilotProductCharacters
import Mathlib.Data.ZMod.ValMinAbs

/-! Odd, harmonic, injective root tags into a nested tuple with the
largest prime possibly enlarged. No signed starter construction is
needed for this antisymmetric (full-root) sector. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotTuple
open Finset CyclePilotEvenRoot CyclePilotResidueBlock
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

theorem tuple_neg_eq (ps : List PrimeNat) (x : Tuple ps) : neg ps x = -x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (-x.1,neg ps x.2)=(-x.1,-x.2)
    rw [ih]

def tupleEvenMask (K : Type*) [Ring K] : (ps : List PrimeNat)→Tuple ps→K
  | [], _ => 1
  | p::ps, x => (evenPrimeMask x.1:K)*tupleEvenMask K ps x.2

theorem tupleEvenMask_reflect (K : Type*) [Ring K] (ps : List PrimeNat) (x : Tuple ps) :
    tupleEvenMask K ps (neg ps x)=tupleEvenMask K ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (evenPrimeMask (-x.1):K)*tupleEvenMask K ps (neg ps x.2)=_
    rw [evenPrimeMask_reflect,ih]
    rfl

theorem tupleEvenMask_harmonic (K : Type*) [Field K] (ps : List PrimeNat)
    (hp : ∀ p∈ps,3≤p.val) : Harmonic ps (tupleEvenMask K ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,fun a=>?_⟩
    · intro t
      change (∑ a : ZMod p.val,(evenPrimeMask a:K)*tupleEvenMask K ps t)=0
      rw [← sum_mul]
      have h3 := hp p (List.mem_cons_self ..)
      have ho := p.property.odd_of_ne_two (by omega)
      have hs := congrArg (fun z : ℤ=>(z:K)) (evenPrimeMask_sum h3 ho)
      rw [Int.cast_sum,Int.cast_zero] at hs
      rw [hs,zero_mul]
    · change Harmonic ps (fun t=>(evenPrimeMask a:K)*tupleEvenMask K ps t)
      have h := ih (fun q hq=>hp q (List.mem_cons_of_mem _ hq))
      simpa using harmonic_linear ps (tupleEvenMask K ps) (tupleEvenMask K ps) h h (evenPrimeMask a:K) 0

theorem tupleEvenMask_unit (K : Type*) [Field K] (h2 : (2:K)≠0)
    (ps : List PrimeNat) (x : Tuple ps) : tupleEvenMask K ps x≠0 := by
  induction ps with
  | nil => exact one_ne_zero
  | cons p ps ih =>
    change (evenPrimeMask x.1:K)*tupleEvenMask K ps x.2≠0
    apply mul_ne_zero _ (ih x.2)
    obtain ⟨k,hk|hk⟩ := evenPrimeMask_signed x.1
    · rw [hk,Int.cast_pow]; simpa using pow_ne_zero k h2
    · rw [hk,Int.cast_neg,Int.cast_pow]; simpa using pow_ne_zero k h2

theorem balanced_inj {r m : ℕ} [NeZero r] [NeZero m] (hr : Odd r) (hm : r≤m) :
    Function.Injective (fun a : ZMod r => (a.valMinAbs:ZMod m)) := by
  intro a b he
  have hd : (m:ℤ)∣a.valMinAbs-b.valMinAbs :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he).symm
  have ha1 := a.valMinAbs_mem_Ioc.1
  have ha2 := a.valMinAbs_mem_Ioc.2
  have hb1 := b.valMinAbs_mem_Ioc.1
  have hb2 := b.valMinAbs_mem_Ioc.2
  obtain ⟨k,hk⟩ := hr
  have hh : |a.valMinAbs-b.valMinAbs|<(m:ℤ) := by
    rw [abs_lt]
    omega
  exact ZMod.injective_valMinAbs (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hh))

theorem balanced_reflect {r m : ℕ} [NeZero r] (hr : Odd r) (a : ZMod r) :
    ((-a).valMinAbs:ZMod m)=-(a.valMinAbs:ZMod m) := by
  obtain ⟨k,hk⟩ := hr
  rw [ZMod.valMinAbs_neg_of_ne_half (by omega),Int.cast_neg]

theorem balanced_sum {r m : ℕ} [NeZero r] (hr : Odd r) :
    ∑ a : ZMod r,(a.valMinAbs:ZMod m)=0 := by
  obtain ⟨k,hk⟩ := hr
  have h : (∑ a:ZMod r,(-a).valMinAbs)=∑ a:ZMod r,a.valMinAbs :=
    Equiv.sum_comp (Equiv.neg _) ZMod.valMinAbs
  have he (a : ZMod r) : (-a).valMinAbs=-a.valMinAbs :=
    ZMod.valMinAbs_neg_of_ne_half (by omega)
  simp_rw [he,sum_neg_distrib] at h
  have hz : (∑ a : ZMod r,a.valMinAbs)=0 := by omega
  have hc := congrArg (fun z : ℤ=>(z:ZMod m)) hz
  simpa only [Int.cast_sum,Int.cast_zero] using hc

theorem axis_sum_odd (p : PrimeNat) (hp : 3≤p.val) : ∑ a : ZMod p.val,a=0 := by
  have he := balanced_sum (r:=p.val) (m:=p.val) (p.property.odd_of_ne_two (by omega))
  simpa only [ZMod.coe_valMinAbs] using he

theorem scale_reflect (p : PrimeNat) (a : ZMod p.val) (ps : List PrimeNat) :
    scaleTuple (-a) ps=scaleTuple a ps :=
  scale_flag (-a) a ps (by simp)

/-- Actual harmonic antisymmetric full-root tuple, with optional
enlargement of the last prime. -/
theorem full_antisym_tuple (r m : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,3≤p.val) (hr : 3≤r.val) (hm : r.val≤m.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val))
    (hlt : ∀p∈lo,p.val<r.val) :
    ∃ H : Tuple (lo++[r])→Tuple (lo++[m]),
      Harmonic _ H ∧ Function.Injective H ∧ ∀ x,H (neg _ x)= -H x := by
  classical
  induction lo with
  | nil =>
    let H : Tuple [r]→Tuple [m] := fun x=>((x.1.valMinAbs:ZMod m.val),())
    have hor := r.property.odd_of_ne_two (by omega)
    refine ⟨H,?_,?_,?_⟩
    · refine ⟨?_,fun _=>trivial⟩
      intro t
      change (∑ a : ZMod r.val,((a.valMinAbs:ZMod m.val),()))=(0:ZMod m.val×Unit)
      apply Prod.ext
      · rw [Prod.fst_sum,Prod.fst_zero]
        exact balanced_sum hor
      · exact Subsingleton.elim (α:=Unit) _ _
    · intro x y he
      apply Prod.ext
      · exact balanced_inj hor hm (congrArg (fun z : Tuple [m]=>z.1) he)
      · exact Subsingleton.elim (α:=Unit) _ _
    · intro x
      apply Prod.ext
      · exact balanced_reflect hor x.1
      · exact Subsingleton.elim (α:=Unit) _ _
  | cons p lo ih =>
    have hp := hlo p (List.mem_cons_self ..)
    have horder' := List.pairwise_cons.mp horder
    have hlo' : ∀q∈lo,3≤q.val := fun q hq=>hlo q (List.mem_cons_of_mem _ hq)
    obtain ⟨U,hUh,hUi,hUr⟩ := ih hlo' horder'.2 (fun q hq=>hlt q (List.mem_cons_of_mem _ hq))
    let A := tupleEvenMask (ZMod p.val) (lo++[r])
    have hA0 : ∀ x,A x≠0 := by
      apply tupleEvenMask_unit
      intro he
      have hd := (ZMod.natCast_eq_zero_iff 2 p.val).1 (by simpa using he)
      have := Nat.le_of_dvd (by decide : 0<2) hd
      omega
    have hAh : Harmonic _ A := by
      apply tupleEvenMask_harmonic
      intro q hq
      rcases List.mem_append.mp hq with h|h
      · exact hlo' q h
      · simp only [List.mem_singleton] at h
        subst q
        exact hr
    have hcoeff : ∀ q∈lo++[m], (Fintype.card (ZMod p.val):ZMod q.val)≠1 := by
      intro q hq
      have hpq : p.val<q.val := by
        rcases List.mem_append.mp hq with h|h
        · exact horder'.1 q h
        · simp only [List.mem_singleton] at h
          subst q
          exact (hlt p (List.mem_cons_self ..)).trans_le hm
      rw [ZMod.card]
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hpq,
        Nat.mod_eq_of_lt (by omega : 1<q.val)] at hv
      omega
    let H : Tuple ((p::lo)++[r])→Tuple ((p::lo)++[m]) :=
      fun x=>(x.1*A x.2,scaleTuple x.1 (lo++[m]) (U x.2))
    refine ⟨H,?_,?_,?_⟩
    · refine ⟨?_,?_⟩
      · intro t
        change (∑ a : ZMod p.val,(a*A t,scaleTuple a (lo++[m]) (U t)))=(0:ZMod p.val×Tuple (lo++[m]))
        apply Prod.ext
        · rw [Prod.fst_sum,Prod.fst_zero,← sum_mul,axis_sum_odd p hp,zero_mul]
        · rw [Prod.snd_sum,Prod.snd_zero]
          exact scale_sum _ _
      · intro a
        apply harmonic_pair
        · simpa using harmonic_linear _ A A hAh hAh a 0
        · exact harmonic_map _ U hUh (scaleHom a _)
    · intro x y he
      have h₁ : x.1*A x.2=y.1*A y.2 := congrArg (fun z : Tuple ((p::lo)++[m])=>z.1) he
      have h₂ : scaleTuple x.1 (lo++[m]) (U x.2)=scaleTuple y.1 (lo++[m]) (U y.2) :=
        congrArg (fun z : Tuple ((p::lo)++[m])=>z.2) he
      have hflag : x.1=0 ↔ y.1=0 := by
        constructor
        · intro h
          have he : y.1*A y.2=0 := by simpa [h] using h₁.symm
          exact (mul_eq_zero.mp he).resolve_right (hA0 y.2)
        · intro h
          have he : x.1*A x.2=0 := by simpa [h] using h₁
          exact (mul_eq_zero.mp he).resolve_right (hA0 x.2)
      rw [← scale_flag x.1 y.1 _ hflag] at h₂
      have hz := hUi (scale_inj x.1 _ hcoeff h₂)
      apply Prod.ext
      · rw [hz] at h₁
        exact mul_right_cancel₀ (hA0 _) h₁
      · exact hz
    · intro x
      apply Prod.ext
      · change (-x.1)*A (neg _ x.2)=-(x.1*A x.2)
        rw [show A (neg _ x.2)=A x.2 from tupleEvenMask_reflect _ _ _,neg_mul]
      · change scaleTuple (-x.1) _ (U (neg _ x.2))=-(scaleTuple x.1 _ (U x.2))
        rw [hUr,scale_reflect]
        exact map_neg (scaleHom x.1 _) (U x.2)

#print axioms tupleEvenMask_harmonic
#print axioms balanced_inj
#print axioms balanced_sum
#print axioms full_antisym_tuple
end CyclePilotTuple

