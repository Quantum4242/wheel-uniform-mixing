import CyclePilotTernaryRepair
import CyclePilotTernarySameTop
import CyclePilotTupleTop

/-! Propagate the central exclusion through the arbitrary list G recursion
and close the ternary same-size label for residue lift. -/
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

theorem label_from_top_avoid (r m : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀ p∈lo,5≤p.val) (hr5 : 5≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val))
    (hm : ∀ p∈lo,p.val≤m.val) (hr : ∀ p∈lo,p.val<r.val)
    (g : ZMod r.val→ZMod m.val) (hgs : ∑ x,g x=0)
    (hg : ∀ x y,g x=g y ↔ x=y ∨ x= -y)
    (hgavoid : ∀ x,g 0 ≠ (-2:ℤ) • g x) :
    ∃ G : Tuple (lo++[r])→Tuple (lo++[m]),
      Harmonic (lo++[r]) G ∧ (∀ x y,G x=G y ↔ x=y ∨ x=neg (lo++[r]) y) ∧
        (∀ x,G (zero (lo++[r])) ≠ (-2:ℤ) • G x) := by
  classical
  induction lo with
  | nil =>
    let G : Tuple [r]→Tuple [m] := fun x=>(g x.1,())
    refine ⟨G,?_,?_,?_⟩
    · refine ⟨fun _=>pair_sum_zero' g (fun _ : ZMod r.val => (0:Unit)) hgs (by simp),fun _=>trivial⟩
    · intro x y
      rcases x with ⟨x,z⟩
      rcases y with ⟨y,t⟩
      cases z
      cases t
      change ((g x,()) : ZMod m.val×Unit) = (g y,()) ↔
        ((x,()) : ZMod r.val×Unit)=(y,()) ∨ ((x,()) : ZMod r.val×Unit)=(-y,())
      simpa [Prod.mk.injEq] using hg x y
    · intro x he
      exact hgavoid x.1 (congrArg (fun z : ZMod m.val×Unit=>z.1) he)
  | cons p lo ih =>
    have hp5 := hlo p (List.mem_cons_self ..)
    have htail (q : PrimeNat) (hq : q∈lo) : 5≤q.val := hlo q (List.mem_cons_of_mem _ hq)
    have horder' := List.pairwise_cons.mp horder
    obtain ⟨U,hUh,hUi,hUavoid⟩ := ih htail horder'.2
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
    obtain ⟨P,hPs,hPzero,hP⟩ := exists_step hchar (by simpa using hp5) A
      (neg (lo++[r])) (zero (lo++[r])) (neg_neg _) (neg_zero _) hA0 hA U hUi s
      (fun a=>scale_inj a _ hcoeff) (fun a b h=>scale_flag a b _ h)
    let G : Tuple ((p::lo)++[r])→Tuple ((p::lo)++[m]) :=
      fun x=>(lower P A (neg (lo++[r])) x.1 x.2,s x.1 (U x.2))
    refine ⟨G,?_,?_,?_⟩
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

    · intro x
      have h2 : (2:ZMod p.val)≠0 := by
        intro he
        have hd := (ZMod.natCast_eq_zero_iff 2 p.val).1 (by simpa using he)
        have hle := Nat.le_of_dvd (by decide : 0<2) hd
        omega
      exact CyclePilotTernaryRepair.avoid_step (zero (lo++[r])) U hUavoid
        (lower P A (neg (lo++[r]))) hPzero
        (fun a=>scaleHom a (lo++[m])) (fun a=>scale_inj a _ hcoeff) h2 x.1 x.2

theorem negTwo_inj (ps : List PrimeNat) (hp : ∀ p∈ps,3≤p.val) :
    Function.Injective (fun x : Tuple ps=>(-2:ℤ) • x) := by
  induction ps with
  | nil => intro x y _; cases x; cases y; rfl
  | cons p ps ih =>
    intro x y he
    apply Prod.ext
    · have h := congrArg (fun z : ZMod p.val×Tuple ps=>z.1) he
      change (-2:ℤ) • x.1 = (-2:ℤ) • y.1 at h
      rw [zsmul_eq_mul,zsmul_eq_mul] at h
      have h2 : (2:ZMod p.val)≠0 := by
        intro he
        have hd := (ZMod.natCast_eq_zero_iff 2 p.val).1 (by simpa using he)
        have hle := Nat.le_of_dvd (by decide : 0<2) hd
        have := hp p (List.mem_cons_self ..)
        omega
      exact mul_left_cancel₀ (by simpa using neg_ne_zero.mpr h2) h
    · exact ih (fun q hq=>hp q (List.mem_cons_of_mem _ hq))
        (congrArg (fun z : ZMod p.val×Tuple ps=>z.2) he)

def three : PrimeNat := ⟨3,by decide⟩

theorem label_ternary_same (r : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,5≤p.val) (hr5 : 5≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val)) (hr : ∀p∈lo,p.val<r.val) :
    ∃ G : Tuple (three::(lo++[r]))→Tuple (three::(lo++[r])),
      Harmonic (three::(lo++[r])) G ∧
        ∀ x y,G x=G y ↔ x=y ∨ x=neg (three::(lo++[r])) y := by
  obtain ⟨h,hh⟩ := r.property.odd_of_ne_two (by omega)
  have hh2 : 2≤h := by omega
  have hchar : ringChar (ZMod r.val)≠2 := by rw [ringChar.eq (ZMod r.val) r.val]; omega
  obtain ⟨g,hg0,hg1,hgs,hg⟩ := CyclePilotTernarySame.special_top_same
    (M := r.val) (Q := ZMod r.val) h hh2 hh hchar (by simpa using hh)
  have hgavoid (x : ZMod r.val) : g 0≠(-2:ℤ) • g x := by
    intro he
    have he' : (-2:ZMod r.val)*1=(-2)*g x := by simpa [hg0,zsmul_eq_mul] using he
    exact hg1 x ((CyclePilotTernary.cancel_neg_two (h+1) (by omega) (by omega : r.val=2*(h+1)-1)) he').symm
  obtain ⟨U,hUh,hUi,hUa⟩ := label_from_top_avoid r r lo hlo hr5 horder
    (fun p hp=>(hr p hp).le) hr g hgs hg hgavoid
  have hpall : ∀ p∈lo++[r],5≤p.val := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact hlo p h
    · simp only [List.mem_singleton] at h
      subst p
      exact hr5
  obtain ⟨L,hL,hLf,hLu⟩ := CyclePilotTernaryRepair.tuple_repair (lo++[r])
    hpall U hUh hUi (negTwo_inj _ (fun p hp=>by have := hpall p hp; omega)) hUa
  let G : Tuple (three::(lo++[r]))→Tuple (three::(lo++[r])) := fun x=>L x.1 x.2
  refine ⟨G,⟨hLf,hLu⟩,?_⟩
  intro x y
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change L a x=L b y ↔ ((a,x):ZMod 3×Tuple (lo++[r]))=(b,y) ∨
    ((a,x):ZMod 3×Tuple (lo++[r]))=(-b,neg (lo++[r]) y)
  constructor
  · intro he
    rcases (hL a b x y).1 he with h|h
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr (Prod.ext h.1 h.2)
  · rintro (h|h)
    · exact (hL a b x y).2 (Or.inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
    · exact (hL a b x y).2 (Or.inr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)

#print axioms label_from_top_avoid
#print axioms negTwo_inj
#print axioms label_ternary_same
end CyclePilotTuple
