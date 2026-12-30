import CyclePilotSignedTop

/-! Signed reflection label through an arbitrary list of odd prime
axes. The missing sign-pair remains excluded through all lower scales. -/
noncomputable section
namespace CyclePilotTuple
open Finset CyclePilotTriangular
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
private theorem pair_sum_zero' {I A B : Type*} [Fintype I] [AddCommMonoid A] [AddCommMonoid B]
    (f : I→A) (g : I→B) (hf : ∑ i,f i=0) (hg : ∑ i,g i=0) :
    (∑ i,(f i,g i))=0 := by
  apply Prod.ext
  · change AddMonoidHom.fst A B (∑ i,(f i,g i))=0
    rw [map_sum]
    exact hf
  · change AddMonoidHom.snd A B (∑ i,(f i,g i))=0
    rw [map_sum]
    exact hg

private theorem avoid_scale_step {K X Y : Type} [Field K] [AddCommGroup Y]
    (k : ℤ) (hk : (k:K)≠0)
    (z : X) (U : X→Y) (hU : ∀ x,U z≠k • U x)
    (lower : K→X→K) (hzero : ∀ a x,lower a x=0 ↔ a=0)
    (s : K→Y→+Y) (hs : ∀ a,Function.Injective (s a))
    (a : K) (x : X) :
    (lower 0 z,s 0 (U z)) ≠ k • (lower a x,s a (U x)) := by
  intro he
  have h1 := congrArg Prod.fst he
  have h1' : lower a x=0 := by
    change lower 0 z = k • lower a x at h1
    rw [(hzero 0 z).2 rfl,zsmul_eq_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hk
  have ha : a=0 := (hzero a x).1 h1'
  subst a
  have hR := congrArg Prod.snd he
  change s 0 (U z)=k • s 0 (U x) at hR
  rw [← map_zsmul] at hR
  exact hU x (hs 0 hR)

theorem signed_from_top (r m : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀ p∈lo,5≤p.val) (hr5 : 5≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val))
    (hm : ∀ p∈lo,p.val≤m.val) (hr : ∀ p∈lo,p.val<r.val)
    (g : ZMod r.val→ZMod m.val) (hgs : ∑ x,g x=0)
    (hg : ∀ x y,g x=g y ↔ x=y ∨ x= -y)
    (hgopp : ∀ x y,g x≠ -g y)
    (hgavoid : ∀ x,g 0 ≠ (-2:ℤ) • g x ∧ g 0 ≠ (2:ℤ) • g x) :
    ∃ G : Tuple (lo++[r])→Tuple (lo++[m]),
      Harmonic (lo++[r]) G ∧ (∀ x y,G x=G y ↔ x=y ∨ x=neg (lo++[r]) y) ∧
        (∀ x y,G x≠ -G y) ∧
        (∀ x,G (zero (lo++[r])) ≠ (-2:ℤ) • G x ∧
          G (zero (lo++[r])) ≠ (2:ℤ) • G x) := by
  classical
  induction lo with
  | nil =>
    let G : Tuple [r]→Tuple [m] := fun x=>(g x.1,())
    refine ⟨G,?_,?_,?_,?_⟩
    · refine ⟨fun _=>pair_sum_zero' g (fun _ : ZMod r.val => (0:Unit)) hgs (by simp),fun _=>trivial⟩
    · intro x y
      rcases x with ⟨x,z⟩
      rcases y with ⟨y,t⟩
      cases z
      cases t
      change ((g x,()) : ZMod m.val×Unit) = (g y,()) ↔
        ((x,()) : ZMod r.val×Unit)=(y,()) ∨ ((x,()) : ZMod r.val×Unit)=(-y,())
      simpa [Prod.mk.injEq] using hg x y
    · intro x y he
      exact hgopp x.1 y.1 (congrArg (fun z : ZMod m.val×Unit=>z.1) he)
    · intro x
      exact ⟨fun he=>(hgavoid x.1).1 (congrArg (fun z : ZMod m.val×Unit=>z.1) he),
        fun he=>(hgavoid x.1).2 (congrArg (fun z : ZMod m.val×Unit=>z.1) he)⟩
  | cons p lo ih =>
    have hp5 := hlo p (List.mem_cons_self ..)
    have htail (q : PrimeNat) (hq : q∈lo) : 5≤q.val := hlo q (List.mem_cons_of_mem _ hq)
    have horder' := List.pairwise_cons.mp horder
    obtain ⟨U,hUh,hUi,hUopp,hUavoid⟩ := ih htail horder'.2
      (fun q hq=>hm q (List.mem_cons_of_mem _ hq))
      (fun q hq=>hr q (List.mem_cons_of_mem _ hq))
    have hchar : ringChar (ZMod p.val)≠2 := by rw [ringChar.eq (ZMod p.val) p.val]; omega
    obtain ⟨c,hc0,_,hcn⟩ := CyclePilotNonsquare.chooseC (K := ZMod p.val) hchar (by simpa using hp5)
    have hc1 : c≠1 := by intro he; subst c; exact hcn IsSquare.one
    have htail' : ∀ q∈lo++[r],5≤q.val := by
      intro q hq
      rcases List.mem_append.mp hq with h|h
      · exact htail q h
      · simp only [List.mem_singleton] at h
        subst q
        exact hr5
    obtain ⟨A,hA0,hAh,hA⟩ := mask (lo++[r]) htail' c hc0 hc1
    let s := fun (a : ZMod p.val) => scaleTuple a (lo++[m])
    have hcoeff : ∀ q∈lo++[m], (Fintype.card (ZMod p.val):ZMod q.val)≠1 := by
      intro q hq
      have hpq : p.val≤q.val := by
        rcases List.mem_append.mp hq with h|h
        · exact (horder'.1 q h).le
        · simp only [List.mem_singleton] at h
          subst q
          exact hm p (List.mem_cons_self ..)
      rw [ZMod.card]
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1<q.val)] at hv
      rcases lt_or_eq_of_le hpq with h|h
      · rw [Nat.mod_eq_of_lt h] at hv
        omega
      · rw [h,Nat.mod_self] at hv
        omega
    obtain ⟨P,hPs,hPzero,hP⟩ := exists_step hchar (by simpa using hp5) A
      (neg (lo++[r])) (zero (lo++[r])) (neg_neg _) (neg_zero _) hA0 hA U hUi s
      (fun a=>scale_inj a _ hcoeff) (fun a b h=>scale_flag a b _ h)
    let G : Tuple ((p::lo)++[r])→Tuple ((p::lo)++[m]) :=
      fun x=>(lower P A (neg (lo++[r])) x.1 x.2,s x.1 (U x.2))
    refine ⟨G,?_,?_,?_,?_⟩
    · refine ⟨?_,?_⟩
      · intro t
        exact pair_sum_zero' _ _
          (lower_harmonic_low P A (neg (lo++[r])) hPs t)
          (scale_sum (lo++[m]) (U t))
      · intro a
        apply harmonic_pair
        · exact harmonic_linear _ A (fun x=>A (neg (lo++[r]) x)) hAh
            (harmonic_reflect _ A hAh) (P a) (P (-a))
        · exact harmonic_map _ U hUh (scaleHom a (lo++[m]))
    · intro x y
      rcases x with ⟨a,x⟩
      rcases y with ⟨b,y⟩
      change ((lower P A (neg (lo++[r])) a x,s a (U x)) : ZMod p.val×Tuple (lo++[m])) =
        (lower P A (neg (lo++[r])) b y,s b (U y)) ↔
        ((a,x): ZMod p.val×Tuple (lo++[r]))=(b,y) ∨
          ((a,x): ZMod p.val×Tuple (lo++[r]))=(-b,neg (lo++[r]) y)
      simpa [Prod.mk.injEq] using hP a b x y
    · intro x y he
      rcases x with ⟨a,x⟩
      rcases y with ⟨b,y⟩
      have hl : lower P A (neg (lo++[r])) a x =
          -lower P A (neg (lo++[r])) b y := congrArg Prod.fst he
      have hf : a=0 ↔ b=0 := by
        rw [← hPzero a x,← hPzero b y,hl,neg_eq_zero]
      have hu : s a (U x) = -s b (U y) := congrArg Prod.snd he
      have hscale : s a=s b := scale_flag a b _ hf
      rw [← hscale] at hu
      change scaleHom a _ (U x) = -scaleHom a _ (U y) at hu
      rw [← map_neg] at hu
      exact hUopp _ _ (scale_inj a _ hcoeff hu)
    · intro x
      have h2 : (2:ZMod p.val)≠0 := by
        intro he
        have hd := (ZMod.natCast_eq_zero_iff 2 p.val).1 (by simpa using he)
        have hle := Nat.le_of_dvd (by decide : 0<2) hd
        omega
      refine ⟨?_,?_⟩
      · exact avoid_scale_step (-2) (by simpa using neg_ne_zero.mpr h2)
          (zero (lo++[r])) U (fun y=>(hUavoid y).1)
          (lower P A (neg (lo++[r]))) hPzero
          (fun a=>scaleHom a (lo++[m])) (fun a=>scale_inj a _ hcoeff) x.1 x.2
      · exact avoid_scale_step 2 (by simpa using h2)
          (zero (lo++[r])) U (fun y=>(hUavoid y).2)
          (lower P A (neg (lo++[r]))) hPzero
          (fun a=>scaleHom a (lo++[m])) (fun a=>scale_inj a _ hcoeff) x.1 x.2

/-- The only ternary mixed-zero flag ambiguity is ruled out by the
two omitted sign-pairs. No additional prime factor is required. -/
theorem signed_ternary_extension (ps qs : List PrimeNat)
    (hp : ∀ p∈ps,5≤p.val) (hq : ∀ p∈qs,3≤p.val)
    (G : Tuple ps→Tuple qs) (hGh : Harmonic ps G)
    (hG : ∀ x y,G x=G y ↔ x=y ∨ x=neg ps y)
    (hopp : ∀ x y,G x≠ -G y)
    (havoid : ∀ x,G (zero ps) ≠ (-2:ℤ) • G x ∧ G (zero ps) ≠ (2:ℤ) • G x) :
    ∃ L : Tuple (three::ps)→Tuple (three::qs),
      Harmonic _ L ∧ (∀ x y,L x=L y ↔ x=y ∨ x=neg _ y) ∧ ∀ x y,L x≠ - L y := by
  classical
  obtain ⟨A,_,hAh,hA⟩ := mask ps hp (2:ZMod 3) (by decide) (by decide)
  obtain ⟨s,hs0,hsn,hsh⟩ := CyclePilotTernaryRepair.mask_sign ps A hA hAh
  let L : Tuple (three::ps)→Tuple (three::qs) :=
    fun x=>CyclePilotTernaryRepair.repair s G x.1 x.2
  have hcan := negTwo_inj qs hq
  refine ⟨L,?_,?_,?_⟩
  · refine ⟨?_,?_⟩
    · intro x
      apply pair_sum_zero'
      · have hs : ∑ a : ZMod 3,a=0 := by decide
        change ∑ a : ZMod 3,a*s x=0
        rw [← sum_mul,hs,zero_mul]
      · exact CyclePilotTernaryRepair.scale3_sum (G x)
    · intro a
      apply harmonic_pair
      · simpa using harmonic_linear ps s (fun _=>0) hsh (harmonic_zero ps) a 0
      · exact harmonic_map ps G hGh (CyclePilotTernaryRepair.scale3Hom a)
  · intro x y
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    change CyclePilotTernaryRepair.repair s G a x=CyclePilotTernaryRepair.repair s G b y ↔
      ((a,x):ZMod 3×Tuple ps)=(b,y) ∨ ((a,x):ZMod 3×Tuple ps)=(-b,neg ps y)
    have hL := CyclePilotTernaryRepair.repair_injective
      (neg ps) (zero ps) (neg_zero ps) s hs0 hsn G hG hcan (fun t=>(havoid t).1) a b x y
    constructor
    · intro he
      rcases hL.mp he with h|h
      · exact Or.inl (Prod.ext h.1 h.2)
      · exact Or.inr (Prod.ext h.1 h.2)
    · rintro (h|h)
      · exact hL.mpr (Or.inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
      · exact hL.mpr (Or.inr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
  · intro x y he
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    change ZMod 3 at a b
    have h1 : a*s x= -(b*s y) := congrArg Prod.fst he
    have h2 : CyclePilotTernaryRepair.scale3 a (G x)=
        -CyclePilotTernaryRepair.scale3 b (G y) := congrArg Prod.snd he
    by_cases ha : a=0 <;> by_cases hb : b=0
    · apply hopp x y
      apply hcan
      simpa [CyclePilotTernaryRepair.scale3,ha,hb,smul_neg] using h2
    · have hmul : b*s y=0 := by rw [ha,zero_mul] at h1; exact neg_eq_zero.mp h1.symm
      have hy : y=zero ps := (hs0 y).1 ((mul_eq_zero.mp hmul).resolve_left hb)
      have hu : (-2:ℤ) • G x= -G (zero ps) := by simpa [CyclePilotTernaryRepair.scale3,ha,hb,hy] using h2
      apply (havoid x).2
      calc
        G (zero ps) = -((-2:ℤ) • G x) := by rw [hu,_root_.neg_neg]
        _ = (2:ℤ) • G x := by rw [← neg_smul]; norm_num
    · have hx : x=zero ps := (hs0 x).1 ((mul_eq_zero.mp (by simpa [hb] using h1)).resolve_left ha)
      have hu : G (zero ps)= -((-2:ℤ) • G y) := by simpa [CyclePilotTernaryRepair.scale3,ha,hb,hx] using h2
      exact (havoid y).2 (by rw [hu,← neg_smul]; norm_num)
    · exact hopp x y (by simpa [CyclePilotTernaryRepair.scale3,ha,hb] using h2)

theorem signed_given_top (r m : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,5≤p.val) (hr7 : 7≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val)) (hr : ∀p∈lo,p.val<r.val)
    (hmlo : r.val+2<m.val) (hmhi : m.val<2*r.val) (hsmall : r.val=7 → m.val=11) :
    ∃ G : Tuple (lo++[r])→Tuple (lo++[m]),
      Harmonic _ G ∧ (∀ x y,G x=G y ↔ x=y ∨ x=neg _ y) ∧
      (∀ x y,G x≠ -G y) ∧ (∀ x,G (zero (lo++[r])) ≠ (-2:ℤ) • G x ∧
        G (zero (lo++[r])) ≠ (2:ℤ) • G x) := by
  obtain ⟨h,hh⟩ := r.property.odd_of_ne_two (by omega)
  have hmo : Odd m.val := m.property.odd_of_ne_two (by omega)
  obtain ⟨g,hgs,hg,hgopp,hga⟩ := CyclePilotSignedTop.top_exists h m.val
    (by omega) (by omega) (by omega) hmo (by intro he; apply hsmall; omega)
  -- Transport along r=2h+1; explicit equality eliminates cast obligations.
  let e : ZMod r.val ≃+* ZMod (2*h+1) := ZMod.ringEquivCongr hh
  let f : ZMod r.val→ZMod m.val := fun a=>g (e a)
  have hfs : ∑ a,f a=0 := by change (∑ a,g (e.toEquiv a))=0; rw [Equiv.sum_comp e.toEquiv]; exact hgs
  have hf : ∀ x y,f x=f y ↔ x=y ∨ x= -y := by
    intro x y
    change g (e x)=g (e y) ↔ _
    rw [hg,← e.map_neg]
    simp only [e.injective.eq_iff]
  have hfopp : ∀ x y,f x≠ -f y := fun x y=>hgopp (e x) (e y)
  have hfa : ∀ x,f 0≠(-2:ℤ) • f x ∧ f 0≠(2:ℤ) • f x := by
    intro x
    simpa [f] using hga (e x)
  exact signed_from_top r m lo hlo (by omega) horder (fun p hp=>by have := hr p hp; omega) hr
    f hfs hf hfopp hfa

theorem signed_choose (r : PrimeNat) (hr7 : 7≤r.val) :
    ∃ m : PrimeNat,r.val+2<m.val ∧ m.val<2*r.val ∧ (r.val=7 → m.val=11) := by
  by_cases he : r.val=7
  · exact ⟨⟨11,by decide⟩,by change r.val+2<11; omega,by change 11<2*r.val; omega,fun _=>rfl⟩
  · obtain ⟨m,hm,hlo,hhi⟩ := CyclePilotStrongBertrand.signed_interval r.val hr7 (r.property.odd_of_ne_two (by omega))
    exact ⟨⟨m,hm⟩,hlo,hhi,fun h=>False.elim (he h)⟩

theorem signed_label (r : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,5≤p.val) (hr7 : 7≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val)) (hr : ∀p∈lo,p.val<r.val) :
    ∃ m : PrimeNat,r.val+2<m.val ∧ m.val<2*r.val ∧
    ∃ G : Tuple (lo++[r])→Tuple (lo++[m]),
      Harmonic _ G ∧ (∀ x y,G x=G y ↔ x=y ∨ x=neg _ y) ∧ ∀ x y,G x≠ -G y := by
  obtain ⟨m,hlo',hhi',hs⟩ := signed_choose r hr7
  obtain ⟨G,hGh,hG,hopp,_⟩ := signed_given_top r m lo hlo hr7 horder hr hlo' hhi' hs
  exact ⟨m,hlo',hhi',G,hGh,hG,hopp⟩

theorem signed_ternary_label (r : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,5≤p.val) (hr7 : 7≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val)) (hr : ∀p∈lo,p.val<r.val) :
    ∃ m : PrimeNat,r.val+2<m.val ∧ m.val<2*r.val ∧
    ∃ G : Tuple (three::(lo++[r]))→Tuple (three::(lo++[m])),
      Harmonic _ G ∧ (∀ x y,G x=G y ↔ x=y ∨ x=neg _ y) ∧ ∀ x y,G x≠ -G y := by
  obtain ⟨m,hlo',hhi',hs⟩ := signed_choose r hr7
  obtain ⟨G,hGh,hG,hopp,havoid⟩ := signed_given_top r m lo hlo hr7 horder hr hlo' hhi' hs
  have hpall : ∀p∈lo++[r],5≤p.val := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact hlo p h
    · simp only [List.mem_singleton] at h
      subst p
      omega
  have hqall : ∀p∈lo++[m],3≤p.val := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · have := hlo p h
      omega
    · simp only [List.mem_singleton] at h
      subst p
      omega
  exact ⟨m,hlo',hhi',signed_ternary_extension _ _ hpall hqall G hGh hG hopp havoid⟩

#print axioms signed_from_top
#print axioms signed_ternary_extension
#print axioms signed_label
#print axioms signed_ternary_label
end CyclePilotTuple
