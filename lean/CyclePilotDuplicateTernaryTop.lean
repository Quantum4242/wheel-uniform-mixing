import CyclePilotDuplicateMarkedTop
import CyclePilotCompactEightfoldTuple

/-! No-gap compact marked two-prime root 3p, p≥11.
The ternary repair uses the newly verified marker collision exclusions. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotDuplicateTop
open CyclePilotTuple CyclePilotTernaryRepair CyclePilotPrimeList
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem ternary_top_tuple (r : PrimeNat) (hr : 11≤r.val) :
    ∃ C : Tuple [three,r]→Tuple [three,r]×ZMod 3,
      Harmonic _ C ∧ (∀ x y,C x=C y ↔ x=y ∨ x=neg _ y) ∧
      (∀ x y,C x≠ -C y) ∧ (∀ x,(C x).2≠0) := by
  classical
  obtain ⟨h,hh⟩ := r.property.odd_of_ne_two (by omega)
  letI : Fact (Nat.Prime (2*h+1)) := ⟨hh ▸ r.property⟩
  obtain ⟨g,w,hgs,hws,hwn,hG,hGn,hGa,hGb⟩ := marked_top_exists h (by omega)
  let e : ZMod r.val ≃+* ZMod (2*h+1) := ZMod.ringEquivCongr hh
  let G : Tuple [r]→Tuple [r] := fun x=>(e.symm (g (e x.1)),())
  let W : Tuple [r]→ZMod 3 := fun x=>w (e x.1)
  have hpair : ∀ x y : Tuple [r],(G x,W x)=(G y,W y) ↔ x=y ∨ x=neg [r] y := by
    intro x y
    rcases x with ⟨x,z⟩
    rcases y with ⟨y,t⟩
    cases z
    cases t
    change (((e.symm (g (e x)),()),w (e x)) : (ZMod r.val×Unit)×ZMod 3)=
      ((e.symm (g (e y)),()),w (e y)) ↔ (x,())=(y,()) ∨ (x,())=(-y,())
    rw [Prod.mk.injEq,Prod.mk.injEq,e.symm.injective.eq_iff]
    simp only [and_true,Prod.mk.injEq]
    have hp := hG (e x) (e y)
    rw [Prod.mk.injEq,← e.map_neg,e.injective.eq_iff,e.injective.eq_iff] at hp
    exact hp
  have hopp : ∀ x y : Tuple [r],G x≠ -G y := by
    intro x y he
    apply hGn (e x.1) (e y.1)
    have hp := congrArg Prod.fst he
    change e.symm (g (e x.1))= -e.symm (g (e y.1)) at hp
    exact e.symm.injective (by simpa using hp)
  have hav : ∀ x : Tuple [r],G (zero [r])=(-2:ℤ) • G x → W (zero [r])≠W x := by
    intro x he
    have hp := congrArg Prod.fst he
    change e.symm (g (e 0))=(-2:ℤ) • e.symm (g (e x.1)) at hp
    have hp' : g 0=(-2:ℤ) • g (e x.1) := e.symm.injective (by rw [map_zsmul]; simpa only [map_zero] using hp)
    simpa [W,zero] using hGa (e x.1) hp'
  have hav' : ∀ x : Tuple [r],G (zero [r])=(2:ℤ) • G x → W (zero [r])≠ -W x := by
    intro x he
    have hp := congrArg Prod.fst he
    change e.symm (g (e 0))=(2:ℤ) • e.symm (g (e x.1)) at hp
    have hp' : g 0=(2:ℤ) • g (e x.1) := e.symm.injective (by rw [map_zsmul]; simpa only [map_zero] using hp)
    simpa [W,zero] using hGb (e x.1) hp'
  have hGh : Harmonic [r] G := by
    refine ⟨fun x=>?_,fun _=>trivial⟩
    change (∑ a : ZMod r.val, (e.symm (g (e a)),()) : ZMod r.val×Unit)=0
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.fst_zero]
      calc
        _ = ∑ y : ZMod (2*h+1),e.symm (g y) := Equiv.sum_comp e.toEquiv _
        _ = 0 := by rw [← map_sum,hgs,map_zero]
    · exact Subsingleton.elim _ _
  have hWh : Harmonic [r] W := by
    refine ⟨fun _=>?_,fun _=>trivial⟩
    change (∑ x : ZMod r.val,w (e x))=0
    exact (Equiv.sum_comp e.toEquiv w).trans hws
  obtain ⟨A,_,hAh,hA⟩ := mask [r] (by intro p hp; simp only [List.mem_singleton] at hp; subst p; omega) (2:ZMod 3) (by decide) (by decide)
  obtain ⟨s,hs0,hsn,hsh⟩ := mask_sign [r] A hA hAh
  let C : Tuple [three,r]→Tuple [three,r]×ZMod 3 := fun x=>markedRepair s G W x.1 x.2
  have hcan := negTwo_inj [r] (by intro p hp; simp only [List.mem_singleton] at hp; subst p; omega)
  refine ⟨C,?_,?_,?_,fun x=>hwn _⟩
  · refine ⟨?_,?_⟩
    · intro x
      apply Prod.ext
      · change (∑ a : ZMod 3,repair s G a x)=0
        apply Prod.ext
        · change AddMonoidHom.fst (ZMod 3) (Tuple [r]) (∑ a : ZMod 3,repair s G a x)=0
          rw [map_sum]
          have hz : ∑ a : ZMod 3,a=0 := by decide
          change (∑ a : ZMod 3,a*s x)=0
          rw [← Finset.sum_mul,hz,zero_mul]
        · change AddMonoidHom.snd (ZMod 3) (Tuple [r]) (∑ a : ZMod 3,repair s G a x)=0
          rw [map_sum]
          exact scale3_sum (G x)
      · change (∑ _a : ZMod 3,W x)=0
        simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    · intro a
      apply harmonic_pair
      · apply harmonic_pair
        · simpa using harmonic_linear [r] s (fun _=>0) hsh (harmonic_zero [r]) a 0
        · exact harmonic_map [r] G hGh (scale3Hom a)
      · exact hWh
  · intro x y
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    change markedRepair s G W a x=markedRepair s G W b y ↔
      ((a,x):Tuple [three,r])=(b,y) ∨ ((a,x):Tuple [three,r])=(-b,neg [r] y)
    change ZMod 3 at a b
    have hL := marked_repair_injective (neg [r]) (zero [r]) (neg_zero _) s hs0 hsn G W hpair hcan hav a b x y
    constructor
    · intro he
      rcases hL.mp he with h|h
      · exact Or.inl (Prod.ext h.1 h.2)
      · exact Or.inr (Prod.ext h.1 h.2)
    · rintro (h|h)
      · exact hL.mpr (Or.inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
      · exact hL.mpr (Or.inr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
  · intro x y
    exact marked_repair_no_opposite (zero [r]) s hs0 G W hopp hcan hav' x.1 y.1 x.2 y.2

#print axioms ternary_top_tuple
end CyclePilotDuplicateTop
