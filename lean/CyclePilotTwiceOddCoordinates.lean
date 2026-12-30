import CyclePilotEvenGapCount

noncomputable section
namespace CyclePilotTwiceOddCoordinates
open scoped BigOperators
open Finset CyclePilotDoubleOddSpectrum CyclePilotFourier
variable {m : ℕ} [NeZero m] [NeZero (2*m)]

def crt (hm : Odd m) : ZMod (2*m) ≃+* ZMod 2 × ZMod m :=
  ZMod.chineseRemainder hm.coprime_two_left

def row (hm : Odd m) (x : ZMod (2*m)) : ZMod 2 := (crt hm x).1
def col (hm : Odd m) (x : ZMod (2*m)) : ZMod m := (crt hm x).2

theorem row_val (hm : Odd m) (x : ZMod (2*m)) : (row hm x).val=x.val%2 := by
  have h : row hm x=(x.val:ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    unfold row
    rw [map_natCast]
    rfl
  rw [h,ZMod.val_natCast]

theorem col_val (hm : Odd m) (x : ZMod (2*m)) : col hm x=(x.val:ZMod m) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  unfold col
  rw [map_natCast]
  rfl

theorem row_add (hm : Odd m) (x y : ZMod (2*m)) : row hm (x+y)=row hm x+row hm y := by
  simp only [row,map_add,Prod.fst_add]

theorem col_add (hm : Odd m) (x y : ZMod (2*m)) : col hm (x+y)=col hm x+col hm y := by
  simp only [col,map_add,Prod.snd_add]

theorem two_oddPart (hm : Odd m) (x : ZMod (2*m)) : 2*oddPart x=col hm x := by
  rw [col_val]
  have hx:=ZMod.val_lt x
  obtain ⟨k,hk⟩ := hm
  unfold oddPart oddPartNat
  split_ifs with h h'
  · have hn : 2*(x.val/2)=x.val := by omega
    have he := congrArg (fun n : ℕ => (n:ZMod m)) hn
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using he
  · have hn : 2*((x.val+m)/2)=x.val+m := by omega
    have he := congrArg (fun n : ℕ => (n:ZMod m)) hn
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_self,add_zero] using he
  · have hn : 2*((x.val-m)/2)+m=x.val := by omega
    have he := congrArg (fun n : ℕ => (n:ZMod m)) hn
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_self,add_zero] using he

private theorem two_injective (hm : Odd m) : Function.Injective (fun z : ZMod m => 2*z) := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime 2 m).2 hm.coprime_two_left
  intro x y he
  change (2:ZMod m)*x=2*y at he
  have hu' : (u : ZMod m)=2 := by exact_mod_cast hu
  rw [← hu'] at he
  have he' := congrArg (fun z : ZMod m => (↑u⁻¹ : ZMod m)*z) he
  simpa [← mul_assoc] using he'

theorem oddPart_add (hm : Odd m) (x y : ZMod (2*m)) : oddPart (x+y)=oddPart x+oddPart y := by
  apply two_injective hm
  change 2*oddPart (x+y)=2*(oddPart x+oddPart y)
  rw [mul_add, two_oddPart hm (x+y), two_oddPart hm x,two_oddPart hm y,col_add]

def coord (hm : Odd m) : ZMod (2*m) ≃ ZMod 2 × ZMod m :=
  Equiv.ofBijective (fun x => (row hm x,oddPart x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · intro x y he
      apply (crt hm).injective
      apply Prod.ext
      · change row hm x=row hm y
        have hr := congrArg (fun a : ZMod 2 × ZMod m => a.1) he
        exact hr
      · change col hm x=col hm y
        rw [← two_oddPart hm x,← two_oddPart hm y]
        exact congrArg (fun z : ZMod m=>2*z) (congrArg (fun a : ZMod 2 × ZMod m => a.2) he)
    · simp [Fintype.card_prod,ZMod.card])

theorem coord_apply (hm : Odd m) (x : ZMod (2*m)) : coord hm x=(row hm x,oddPart x) := rfl

theorem oddPart_nonzero_of_even (hm : Odd m) (d : ZMod (2*m)) (hd : d≠0)
    (he : d.val%2=0) : oddPart d≠0 := by
  intro hz
  apply hd
  apply (crt hm).injective
  apply Prod.ext
  · change row hm d=_
    have hr := row_val hm d
    rw [he] at hr
    have hr0 : row hm d=0 := ZMod.val_injective 2 hr
    rw [hr0,map_zero]
    rfl
  · change col hm d=_
    rw [← two_oddPart hm d,hz,mul_zero,map_zero]
    rfl

#print axioms coord
#print axioms oddPart_add
#print axioms oddPart_nonzero_of_even
end CyclePilotTwiceOddCoordinates
