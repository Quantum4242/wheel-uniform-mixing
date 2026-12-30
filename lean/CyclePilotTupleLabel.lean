import CyclePilotTupleMask
import CyclePilotTwoPrimeBertrand

/-! Arbitrary ordered prime-list reflection label construction.
Nested target groups are scaled componentwise by each newly introduced
low-axis zero flag. -/
noncomputable section
namespace CyclePilotTuple
open Finset CyclePilotTriangular
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

def tupleGroup : ∀ ps, AddCommGroup (Tuple ps)
  | [] => inferInstanceAs (AddCommGroup Unit)
  | p::ps => by
    letI := tupleGroup ps
    exact inferInstanceAs (AddCommGroup (ZMod p.val×Tuple ps))
instance (ps : List PrimeNat) : AddCommGroup (Tuple ps) := tupleGroup ps

def tupleFinite : ∀ ps,Fintype (Tuple ps)
  | [] => inferInstanceAs (Fintype Unit)
  | p::ps => by
    letI := tupleFinite ps
    exact inferInstanceAs (Fintype (ZMod p.val×Tuple ps))
instance (ps : List PrimeNat) : Fintype (Tuple ps) := tupleFinite ps

theorem card_tuple (ps : List PrimeNat) :
    Fintype.card (Tuple ps) = (ps.map Subtype.val).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change Fintype.card (ZMod p.val×Tuple ps) = _
    rw [Fintype.card_prod,ZMod.card,ih]
    rfl

private theorem pair_sum_zero {I A B : Type*} [Fintype I] [AddCommMonoid A] [AddCommMonoid B]
    (f : I→A) (g : I→B) (hf : ∑ i,f i=0) (hg : ∑ i,g i=0) :
    (∑ i,(f i,g i))=0 := by
  apply Prod.ext
  · change AddMonoidHom.fst A B (∑ i,(f i,g i))=0
    rw [map_sum]
    exact hf
  · change AddMonoidHom.snd A B (∑ i,(f i,g i))=0
    rw [map_sum]
    exact hg

theorem harmonic_pair {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (ps : List PrimeNat) (f : Tuple ps→A) (g : Tuple ps→B)
    (hf : Harmonic ps f) (hg : Harmonic ps g) :
    Harmonic ps (fun x=>(f x,g x)) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨fun t=>pair_sum_zero _ _ (hf.1 t) (hg.1 t),
      fun a=>ih _ _ (hf.2 a) (hg.2 a)⟩

variable {K : Type*} [Field K] [Fintype K]

def scaleTuple (a : K) : ∀ ps,Tuple ps→Tuple ps
  | [],x => x
  | p::ps,x => (scaleCoeff a*x.1,scaleTuple a ps x.2)

theorem scale_zero (a : K) (ps : List PrimeNat) : scaleTuple a ps 0=0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (scaleCoeff a*(0:ZMod p.val),scaleTuple a ps 0)=(0,0)
    rw [mul_zero,ih]

theorem scale_add (a : K) (ps : List PrimeNat) (x y : Tuple ps) :
    scaleTuple a ps (x+y)=scaleTuple a ps x+scaleTuple a ps y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (scaleCoeff a*(x.1+y.1),scaleTuple a ps (x.2+y.2)) =
      (scaleCoeff a*x.1+scaleCoeff a*y.1,scaleTuple a ps x.2+scaleTuple a ps y.2)
    rw [mul_add,ih]

def scaleHom (a : K) (ps : List PrimeNat) : Tuple ps→+Tuple ps where
  toFun := scaleTuple a ps
  map_zero' := scale_zero a ps
  map_add' := scale_add a ps

theorem scale_inj (a : K) (ps : List PrimeNat)
    (hc : ∀ p∈ps,(Fintype.card K:ZMod p.val)≠1) :
    Function.Injective (scaleTuple a ps) := by
  induction ps with
  | nil => exact fun _ _ h=>h
  | cons p ps ih =>
    intro x y he
    apply Prod.ext
    · apply mul_left_cancel₀ (scaleCoeff_nonzero (hc p (List.mem_cons_self ..)) a)
      exact congrArg (fun z : ZMod p.val×Tuple ps=>z.1) he
    · exact ih (fun q hq=>hc q (List.mem_cons_of_mem _ hq))
        (congrArg (fun z : ZMod p.val×Tuple ps=>z.2) he)

theorem scale_flag (a b : K) (ps : List PrimeNat) (h : a=0 ↔ b=0) :
    scaleTuple a ps=scaleTuple b ps := by
  classical
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext x
    change (scaleCoeff a*x.1,scaleTuple a ps x.2)=(scaleCoeff b*x.1,scaleTuple b ps x.2)
    rw [ih]
    by_cases ha : a=0
    · simp [scaleCoeff,ha,h.mp ha]
    · have hb : b≠0 := fun hb=>ha (h.mpr hb)
      simp [scaleCoeff,ha,hb]

theorem scale_sum (ps : List PrimeNat) (x : Tuple ps) :
    ∑ a : K,scaleTuple a ps x=0 := by
  induction ps with
  | nil =>
    change (∑ _ : K, (() : Unit))=0
    exact Subsingleton.elim _ _
  | cons p ps ih =>
    change (∑ a : K,(scaleCoeff a*x.1,scaleTuple a ps x.2))=(0:ZMod p.val×Tuple ps)
    apply pair_sum_zero
    · rw [← sum_mul,scaleCoeff_sum,zero_mul]
    · exact ih x.2

/-- Numerical top map supplied as a premise. The induction creates
all remaining axes simultaneously, including harmonicity and exact
reflection-orbit separation. -/
theorem label_from_top (r m : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀ p∈lo,5≤p.val) (hr5 : 5≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val))
    (hm : ∀ p∈lo,p.val≤m.val) (hr : ∀ p∈lo,p.val<r.val)
    (g : ZMod r.val→ZMod m.val) (hgs : ∑ x,g x=0)
    (hg : ∀ x y,g x=g y ↔ x=y ∨ x= -y) :
    ∃ G : Tuple (lo++[r])→Tuple (lo++[m]),
      Harmonic (lo++[r]) G ∧ ∀ x y,G x=G y ↔ x=y ∨ x=neg (lo++[r]) y := by
  classical
  induction lo with
  | nil =>
    let G : Tuple [r]→Tuple [m] := fun x=>(g x.1,())
    refine ⟨G,?_,?_⟩
    · refine ⟨fun _=>pair_sum_zero g (fun _ : ZMod r.val => (0:Unit)) hgs (by simp),fun _=>trivial⟩
    · intro x y
      rcases x with ⟨x,z⟩
      rcases y with ⟨y,t⟩
      cases z
      cases t
      change ((g x,()) : ZMod m.val×Unit) = (g y,()) ↔
        ((x,()) : ZMod r.val×Unit)=(y,()) ∨ ((x,()) : ZMod r.val×Unit)=(-y,())
      simpa [Prod.mk.injEq] using hg x y
  | cons p lo ih =>
    have hp5 := hlo p (List.mem_cons_self ..)
    have htail (q : PrimeNat) (hq : q∈lo) : 5≤q.val := hlo q (List.mem_cons_of_mem _ hq)
    have horder' := List.pairwise_cons.mp horder
    obtain ⟨U,hUh,hUi⟩ := ih htail horder'.2
      (fun q hq=>hm q (List.mem_cons_of_mem _ hq))
      (fun q hq=>hr q (List.mem_cons_of_mem _ hq))
    have hchar : ringChar (ZMod p.val)≠2 := by rw [ringChar.eq (ZMod p.val) p.val]; omega
    obtain ⟨c,hc0,_,hcn⟩ := CyclePilotNonsquare.chooseC (K := ZMod p.val) hchar (by simpa using hp5)
    have hc1 : c≠1 := by intro he; subst c; exact hcn IsSquare.one
    have htail' : ∀ q∈lo++[r],5≤q.val := by
      intro q hq
      rcases List.mem_append.mp hq with h|h
      · exact htail q h
      · simp only [List.mem_singleton] at h; subst q; exact hr5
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
    obtain ⟨P,hPs,_,hP⟩ := exists_step hchar (by simpa using hp5) A
      (neg (lo++[r])) (zero (lo++[r])) (neg_neg _) (neg_zero _) hA0 hA U hUi s
      (fun a=>scale_inj a _ hcoeff) (fun a b h=>scale_flag a b _ h)
    let G : Tuple ((p::lo)++[r])→Tuple ((p::lo)++[m]) :=
      fun x=>(lower P A (neg (lo++[r])) x.1 x.2,s x.1 (U x.2))
    refine ⟨G,?_,?_⟩
    · refine ⟨?_,?_⟩
      · intro t
        exact pair_sum_zero _ _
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

#print axioms card_tuple
#print axioms harmonic_pair
#print axioms scale_inj
#print axioms scale_sum
#print axioms label_from_top
end CyclePilotTuple
