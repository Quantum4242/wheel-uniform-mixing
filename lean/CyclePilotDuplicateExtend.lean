import CyclePilotDuplicateBase
import CyclePilotEvenPrimeMask

/-! Recursion over the lower prime axes. The main projection scales
triangularly, while the independent marker uses an even unit mask. -/
noncomputable section
namespace CyclePilotDuplicateTop
open Finset CyclePilotTuple CyclePilotTriangular CyclePilotEvenRoot
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem marked_extend (p : PrimeNat) (ps : List PrimeNat) (D : Marked ps)
    (hp : 5≤p.val) (hlt : ∀q∈ps,p.val<q.val) : Nonempty (Marked (p::ps)) := by
  classical
  obtain ⟨h2,h21⟩ := two_ne p hp
  obtain ⟨B⟩ := D.masks p hp
  have hB := maskSplit B.o B.A (neg ps) (zero ps) B.ho B.hAsupp
  have hchar : ringChar (ZMod p.val)≠2 := by rw [ringChar.eq (ZMod p.val) p.val]; omega
  obtain ⟨P,hP,hP0,hPs,hp0,hpp⟩ := CyclePilotNonsquare.existsPermutation
    (K:=ZMod p.val) hchar (by simpa using hp)
  let S := fun a : ZMod p.val=>scaleHom a ps
  have hcoeff : ∀ r∈ps,(Fintype.card (ZMod p.val):ZMod r.val)≠1 := by
    intro r hr
    have hpr := hlt r hr
    rw [ZMod.card]
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hpr,
      Nat.mod_eq_of_lt (by omega : 1<r.val)] at hv
    omega
  have hSi (a : ZMod p.val) : Function.Injective (S a) := scale_inj a _ hcoeff
  have hSf (a b : ZMod p.val) (h : a=0 ↔ b=0) : S a=S b := by
    ext x
    exact congrFun (scale_flag a b ps h) x
  let v : ZMod p.val→ZMod 3 := fun a=>(evenPrimeMask a:ℤ)
  have hv (a : ZMod p.val) : v a≠0 := by
    obtain ⟨k,hk|hk⟩ := evenPrimeMask_signed a
    · simp [v,hk,Int.cast_pow,show (2:ZMod 3)≠0 by decide]
    · simp [v,hk,Int.cast_neg,Int.cast_pow,show (2:ZMod 3)≠0 by decide]
  have hvr (a : ZMod p.val) : v (-a)=v a := by simp only [v,evenPrimeMask_reflect]
  have hvs : ∑ a,v a=0 := by
    have h := congrArg (fun z:ℤ=>(z:ZMod 3)) (evenPrimeMask_sum (by omega : 3≤p.val)
      (p.property.odd_of_ne_two (by omega)))
    simpa [v,Int.cast_sum] using h
  let L := lower P B.A (neg ps)
  have hz := zero_flag P B.A (neg ps) (zero ps) (neg_zero _) B.hA0 hB hP.1 hP0 hp0
  let G : Tuple (p::ps)→Tuple (p::ps) := fun x=>(L x.1 x.2,S x.1 (D.G x.2))
  let W : Tuple (p::ps)→ZMod 3 := fun x=>v x.1*D.W x.2
  have center (k : ℤ) (hk : (k:ZMod p.val)≠0) (x : Tuple (p::ps))
      (e : G (zero _)=k • G x) : x.1=0 ∧ D.G (zero ps)=k • D.G x.2 := by
    have hl : L 0 (zero ps)=k • L x.1 x.2 := congrArg Prod.fst e
    rw [show L 0 (zero ps)=0 from (hz _ _).mpr rfl,zsmul_eq_mul] at hl
    have ha := (hz x.1 x.2).mp ((mul_eq_zero.mp hl.symm).resolve_left hk)
    have hu : S 0 (D.G (zero ps))=k • S x.1 (D.G x.2) := congrArg Prod.snd e
    rw [ha,←map_zsmul] at hu
    exact ⟨ha,hSi 0 hu⟩
  refine ⟨⟨fun x=>(x.1,D.σ x.2),G,W,?_,?_,?_,?_,?_,?_,
    fun x=>mul_ne_zero (hv _) (D.neverZero _),?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun x=>Prod.ext rfl (D.inv x.2)
  · exact Prod.ext rfl D.fixZero
  · exact fun x=>Prod.ext rfl (D.comm x.2)
  · intro q hq
    obtain ⟨E⟩ := D.masks q hq
    exact invariant_masks_extend p ps D.σ E hp 2 (two_ne q hq).1 (two_ne q hq).2
  · refine ⟨?_,?_⟩
    · intro x
      change (∑ a : ZMod p.val,(L a x,S a (D.G x)) : ZMod p.val×Tuple ps)=0
      apply Prod.ext
      · rw [Prod.fst_sum,Prod.fst_zero]
        exact lower_harmonic_low P B.A (neg ps) hPs x
      · rw [Prod.snd_sum,Prod.snd_zero]
        exact scale_sum ps (D.G x)
    · intro a
      exact harmonic_pair ps _ _
        (harmonic_linear ps B.A (fun x=>B.A (neg ps x)) B.hAh
          (harmonic_reflect _ _ B.hAh) (P a) (P (-a))) (harmonic_map ps D.G D.main (S a))
  · refine ⟨?_,?_⟩
    · intro x
      change (∑ a,v a*D.W x)=0
      rw [←sum_mul,hvs,zero_mul]
    · intro a
      change Harmonic ps (fun x=>v a*D.W x)
      simpa using harmonic_linear ps D.W D.W D.marker D.marker (v a) 0
  · intro x
    change v (-x.1)*D.W (neg ps x.2)=v x.1*D.W x.2
    rw [hvr,D.symm]
  · intro x he hw
    exact D.separates x.2 (fun e=>he (Prod.ext rfl e)) (mul_left_cancel₀ (hv x.1) hw)
  · rintro ⟨a,x⟩ ⟨b,y⟩
    have H := coarse_triangular_step P B.A (neg ps) D.σ (zero ps) (neg_neg _) (neg_zero _)
      D.inv D.fixZero D.comm B.hAσ B.hA0 hB hP.1 hP0 hp0 hpp D.G S D.coarse hSi hSf a b x y
    simp only [←Prod.mk.injEq] at H
    exact H
  · intro x y he
    have hl : L x.1 x.2= -L y.1 y.2 := congrArg Prod.fst he
    have hu : S x.1 (D.G x.2)= -S y.1 (D.G y.2) := congrArg Prod.snd he
    have hf : x.1=0 ↔ y.1=0 := by
      rw [←hz x.1 x.2,←hz y.1 y.2,show lower P B.A (neg ps) x.1 x.2= _ from hl,neg_eq_zero]
    rw [←hSf _ _ hf,←map_neg] at hu
    exact D.noOpp _ _ (hSi _ hu)
  · intro x e
    obtain ⟨ha,h⟩ := center (-2) (by simpa using neg_ne_zero.mpr h2) x e
    change v 0*D.W (zero ps)≠v x.1*D.W x.2
    rw [ha]
    exact fun eq=>D.avoidMinus x.2 h (mul_left_cancel₀ (hv 0) eq)
  · intro x e
    obtain ⟨ha,h⟩ := center 2 (by simpa using h2) x e
    change v 0*D.W (zero ps)≠ -(v x.1*D.W x.2)
    rw [ha,←mul_neg]
    exact fun eq=>D.avoidPlus x.2 h (mul_left_cancel₀ (hv 0) eq)

theorem marked_list (lo : List PrimeNat) (q : PrimeNat) (hq : 11≤q.val)
    (hlo : ∀p∈lo,5≤p.val) (hord : lo.Pairwise (fun p r=>p.val<r.val))
    (hlt : ∀p∈lo,p.val<q.val) : Nonempty (Marked (lo++[q])) := by
  induction lo with
  | nil => exact marked_base q hq
  | cons p ps ih =>
    obtain ⟨hl,ho⟩ := List.pairwise_cons.mp hord
    obtain ⟨D⟩ := ih (fun a ha=>hlo a (List.mem_cons_of_mem _ ha)) ho
      (fun a ha=>hlt a (List.mem_cons_of_mem _ ha))
    apply marked_extend p _ D (hlo p (by simp))
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hl a h
    · simp only [List.mem_singleton] at h
      subst a
      exact hlt p (by simp)

#print axioms marked_extend
#print axioms marked_list
end CyclePilotDuplicateTop
