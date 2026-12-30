import CyclePilotTernaryDelayedTop

/-! Arbitrary-depth triangular decoder that postpones the sign resolution.
The first projection identifies every lower axis and the top first tag;
a harmonic mask factors through that projection in every odd field. -/
noncomputable section
namespace CyclePilotTuple
open Finset CyclePilotTriangular
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem nz_mask {X : Type} [Fintype X] (hn : 2≤Fintype.card X)
    (K : Type) [Field K] (c : K) (hc0 : c≠0) (hc1 : c≠1) :
    ∃ f : X→K, (∀ x,f x≠0) ∧ (∑ x,f x)=0 := by
  let k:=Fintype.card X-2
  let e : X ≃ Fin (k+2) := Fintype.equivOfCardEq (by simp [k]; omega)
  obtain ⟨d,hdn,hds⟩ := CyclePilotHarmonicMask.nonzeroSum k c hc0 hc1 0
  refine ⟨fun x=>d (e x),fun x=>hdn _,?_⟩
  rw [Equiv.sum_comp e]
  exact hds

private theorem odd_two_ne (p : PrimeNat) (hp : 3≤p.val) : (2:ZMod p.val)≠0 := by
  intro he
  have hd := (ZMod.natCast_eq_zero_iff 2 p.val).1 (by simpa using he)
  exact (not_le_of_gt (show 2<p.val by omega)) (Nat.le_of_dvd (by decide) hd)

private theorem odd_neg_one (p : PrimeNat) (hp : 3≤p.val) : (-1:ZMod p.val)≠1 := by
  intro he
  apply odd_two_ne p hp
  linear_combination -he

private theorem sum_axis (p : PrimeNat) (hp : 3≤p.val) :
    (∑ a : ZMod p.val,a)=0 := by
  have he : (∑ a : ZMod p.val,-a)=(∑ a : ZMod p.val,a) := Equiv.sum_comp (Equiv.neg _) id
  rw [sum_neg_distrib] at he
  have hz : (2:ZMod p.val)*(∑ a : ZMod p.val,a)=0 := by linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (odd_two_ne p hp)

private theorem sum_pair_zero {X A B : Type} [Fintype X] [AddCommMonoid A] [AddCommMonoid B]
    (f : X→A) (g : X→B) (hf : ∑ x,f x=0) (hg : ∑ x,g x=0) :
    (∑ x,(f x,g x))=0 := by
  apply Prod.ext
  · change AddMonoidHom.fst A B (∑ x,(f x,g x))=0
    rw [map_sum]
    exact hf
  · change AddMonoidHom.snd A B (∑ x,(f x,g x))=0
    rw [map_sum]
    exact hg

private theorem harm_mul {K : Type} [Field K] (ps : List PrimeNat)
    (f : Tuple ps→K) (hf : Harmonic ps f) (a : K) :
    Harmonic ps (fun x=>a*f x) := by
  simpa using harmonic_linear ps f f hf hf a 0

/-- All lower axes including the factor 3 can be adjoined via this
one recursion; masks are nonvanishing and depend only on U. -/
theorem delayed_tuple (r m : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀ p∈lo,3≤p.val) (hr7 : 7≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val))
    (hmlo : ∀p∈lo,p.val≤m.val) (hmr : m.val<r.val) (hgap : (r.val+1)/2<m.val)
    (g : ZMod r.val→ZMod m.val) (v : ZMod r.val→ZMod 3)
    (hgs : ∑ x,g x=0) (hvs : ∑ x,v x=0) (hvn : ∀x,v x≠0)
    (hgv : Function.Injective (fun x=>(g x,v x)))
    (hgmask : ∀ (K : Type) [Field K] (c : K), c≠0 → c≠1 →
      ∃ D : ZMod r.val→K, (∀ x,D x≠0) ∧ (∑ x,D x)=0 ∧
        ∀ x y,g x=g y → D x=D y) :
    ∃ (U : Tuple (lo++[r])→Tuple (lo++[m])) (V : Tuple (lo++[r])→ZMod 3),
      Harmonic (lo++[r]) U ∧ Harmonic (lo++[r]) V ∧
      (∀ x,V x≠0) ∧ Function.Injective (fun x=>(U x,V x)) ∧
      ∀ (K : Type) [Field K] (c : K), c≠0 → c≠1 →
        ∃ A : Tuple (lo++[r])→K, (∀ x,A x≠0) ∧ Harmonic (lo++[r]) A ∧
          ∀ x y,U x=U y → A x=A y := by
  classical
  induction lo with
  | nil =>
    let U : Tuple [r]→Tuple [m] := fun x=>(g x.1,())
    let V : Tuple [r]→ZMod 3 := fun x=>v x.1
    refine ⟨U,V,?_,?_,fun x=>hvn x.1,?_,?_⟩
    · exact ⟨fun _=>sum_pair_zero g (fun _ : ZMod r.val=>(0:Unit)) hgs (by simp),fun _=>trivial⟩
    · exact ⟨fun _=>hvs,fun _=>trivial⟩
    · intro x y he
      apply Prod.ext
      · apply hgv
        exact Prod.ext (congrArg (fun t : Tuple [m]×ZMod 3=>t.1.1) he)
          (congrArg (fun t : Tuple [m]×ZMod 3=>t.2) he)
      · exact Subsingleton.elim (α:=Unit) x.2 y.2
    · intro K _ c hc0 hc1
      obtain ⟨D,hDn,hDs,hD⟩ := hgmask K c hc0 hc1
      exact ⟨fun x=>D x.1,fun x=>hDn x.1,⟨fun _=>hDs,fun _=>trivial⟩,
        fun x y h=>hD x.1 y.1 (congrArg (fun t : Tuple [m]=>t.1) h)⟩
  | cons p lo ih =>
    have hp := hlo p (List.mem_cons_self ..)
    have ho := List.pairwise_cons.mp horder
    obtain ⟨U,V,hUh,hVh,hVn,hUV,hmask⟩ := ih
      (fun q hq=>hlo q (List.mem_cons_of_mem _ hq)) ho.2
      (fun q hq=>hmlo q (List.mem_cons_of_mem _ hq))
    obtain ⟨A,hAn,hAh,hA⟩ := hmask (ZMod p.val) (-1) (by simp) (odd_neg_one p hp)
    obtain ⟨B,hBn,hBs⟩ := nz_mask (X := ZMod p.val) (by simpa using (show 2≤p.val by omega))
      (ZMod 3) (-1) (by decide) (by decide)
    let s := fun (a : ZMod p.val)=>scaleTuple a (lo++[m])
    have hcoeff : ∀ q∈lo++[m], (Fintype.card (ZMod p.val):ZMod q.val)≠1 := by
      intro q hq
      have hpq : p.val≤q.val := by
        rcases List.mem_append.mp hq with h|h
        · exact (ho.1 q h).le
        · simp only [List.mem_singleton] at h
          subst q
          exact hmlo p (List.mem_cons_self ..)
      rw [ZMod.card]
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1<q.val)] at hv
      rcases lt_or_eq_of_le hpq with h|h
      · rw [Nat.mod_eq_of_lt h] at hv
        omega
      · rw [h,Nat.mod_self] at hv
        omega
    let U' : Tuple ((p::lo)++[r])→Tuple ((p::lo)++[m]) :=
      fun x=>(x.1*A x.2,s x.1 (U x.2))
    let V' : Tuple ((p::lo)++[r])→ZMod 3 := fun x=>B x.1*V x.2
    have decode {x y : Tuple ((p::lo)++[r])} (he : U' x=U' y) :
        x.1=y.1 ∧ U x.2=U y.2 := by
      have hfirst : x.1*A x.2=y.1*A y.2 := congrArg Prod.fst he
      have hflag : x.1=0 ↔ y.1=0 := by
        constructor <;> intro h
        · rw [h,zero_mul] at hfirst
          exact (mul_eq_zero.mp hfirst.symm).resolve_right (hAn _)
        · rw [h,zero_mul] at hfirst
          exact (mul_eq_zero.mp hfirst).resolve_right (hAn _)
      have hsecond : s x.1 (U x.2)=s y.1 (U y.2) := congrArg Prod.snd he
      have hs : s x.1=s y.1 := scale_flag _ _ _ hflag
      rw [← hs] at hsecond
      have hUe := scale_inj x.1 _ hcoeff hsecond
      rw [hA _ _ hUe] at hfirst
      exact ⟨mul_right_cancel₀ (hAn _) hfirst,hUe⟩
    refine ⟨U',V',?_,?_,fun x=>mul_ne_zero (hBn _) (hVn _),?_,?_⟩
    · refine ⟨?_,?_⟩
      · intro t
        exact sum_pair_zero _ _ (by change (∑ a : ZMod p.val,a*A t)=0; rw [← sum_mul,sum_axis p hp,zero_mul]) (scale_sum _ (U t))
      · intro a
        exact harmonic_pair _ _ _ (harm_mul _ A hAh a) (harmonic_map _ U hUh (scaleHom a _))
    · exact ⟨fun t=>by change (∑ a,B a*V t)=0; rw [← sum_mul,hBs,zero_mul],
        fun a=>harm_mul _ V hVh (B a)⟩
    · intro x y he
      obtain ⟨ha,hu⟩ := decode (congrArg Prod.fst he)
      have hv : B x.1*V x.2=B y.1*V y.2 := congrArg Prod.snd he
      rw [ha] at hv
      exact Prod.ext ha (hUV (Prod.ext hu (mul_left_cancel₀ (hBn _) hv)))
    · intro K _ c hc0 hc1
      obtain ⟨C,hCn,hCh,hC⟩ := hmask K c hc0 hc1
      obtain ⟨D,hDn,hDs⟩ := nz_mask (X:=ZMod p.val) (by simpa using (show 2≤p.val by omega)) K c hc0 hc1
      refine ⟨fun x=>D x.1*C x.2,fun x=>mul_ne_zero (hDn _) (hCn _),?_,?_⟩
      · exact ⟨fun t=>by change (∑ a,D a*C t)=0; rw [← sum_mul,hDs,zero_mul],
          fun a=>harm_mul _ C hCh (D a)⟩
      · intro x y he
        obtain ⟨ha,hu⟩ := decode he
        exact congrArg₂ (· * ·) (congrArg D ha) (hC _ _ hu)

theorem label_ternary_delayed_given (r m : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀ p∈lo,5≤p.val) (hr7 : 7≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val)) (hr : ∀p∈lo,p.val<r.val)
    (hmlo : ∀p∈lo,p.val≤m.val) (hmr : m.val<r.val) (hgap : (r.val+1)/2<m.val) :
    ∃ J : Tuple (three::(lo++[r]))→Tuple (three::(lo++[m]))×ZMod 3,
      Harmonic _ J ∧ Function.Injective J ∧ ∀ x,(J x).2≠0 := by
  have hlo' : ∀ p∈three::lo,3≤p.val := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · decide
    · have := hlo p h
      omega
  have horder' : (three::lo).Pairwise (fun p q=>p.val<q.val) := by
    refine List.pairwise_cons.mpr ⟨?_,horder⟩
    intro p hp
    have := hlo p hp
    change 3<p.val
    omega
  have hmlo' : ∀p∈three::lo,p.val≤m.val := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · change 3≤m.val
      omega
    · exact hmlo p h
  obtain ⟨g,v,hgs,hvs,hvn,hgv,hgm⟩ := top_delayed r m hr7 hmr hgap
  obtain ⟨U,V,hU,hV,hVn,hUV,_⟩ := delayed_tuple r m (three::lo) hlo' hr7 horder' hmlo' hmr hgap
    g v hgs hvs hvn hgv hgm
  exact ⟨fun x=>(U x,V x),harmonic_pair _ _ _ hU hV,hUV,hVn⟩

#print axioms delayed_tuple
#print axioms label_ternary_delayed_given
end CyclePilotTuple
