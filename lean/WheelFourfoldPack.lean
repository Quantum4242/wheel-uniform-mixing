import WheelSectorCriterion
import CyclePilotFourfoldSectorTags

noncomputable section
namespace WheelFourfoldPack
open scoped BigOperators
open Finset WheelOddFamilies WheelSectorCriterion WheelCycleLift
open CyclePilotPrimePowerPhysical CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotFourier CyclePilotOddGapCount CyclePilotProjection
variable {t:ℕ} [NeZero (4*t)]

/-- The only zero-spectrum positions for every order divisible by four.
The half-turn fibre changes the eigenvalue sign, so ordinary reflection
of the cycle determines both zero positions with no trigonometric search. -/
theorem zero_iff (x:ZMod (4*t)) : lam x=0 ↔ x=(t:ℤ)∨x= -(t:ℤ) := by
  have ht : 0<t := by have := NeZero.pos (4*t); omega
  have hd : (2*t:ℕ)<4*t := by omega
  let d : ZMod (4*t) := (2*t:ℕ)
  have hdval : d.val=2*t := ZMod.val_natCast_of_lt hd
  have hdne : d≠0 := by intro h; simp [h] at hdval; omega
  have hf := eigenvalue_fibre_sum 2 Nat.prime_two (by omega : 2∣4*t) x
  rw [show 4*t/2=2*t by omega] at hf
  have hf' : eigenvalue x+eigenvalue (x+d)=0 := by simpa [Fin.sum_univ_two,d] using hf
  have hl : lam x+lam (x+d)=0 := by simpa [lam,Complex.add_re] using congrArg Complex.re hf'
  have he : lam x=0 ↔ x+d= -x := by
    constructor
    · intro hz
      have heq : lam (x+d)=lam x := by linarith
      rcases (lam_eq_iff _ _).mp heq with h|h
      · exact False.elim (hdne (by linear_combination h))
      · exact h
    · intro h; rw [h,lam_neg] at hl; linarith
  rw [he]
  have ha : ((t:ℕ):ZMod (4*t)).val=t := ZMod.val_natCast_of_lt (by omega)
  have hb : (-((t:ℕ):ZMod (4*t))).val=3*t := by
    rw [val_neg_reflect,ha]; simp [CyclePilotReduction.reflectExponent,show t≠0 by omega]; omega
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_add,hdval,val_neg_reflect] at hv
    unfold CyclePilotReduction.reflectExponent at hv
    have hx := ZMod.val_lt x
    have hz:x.val=t∨x.val=3*t := by
      by_cases hz:x.val=0
      · rw [hz,zero_add,if_pos rfl,Nat.mod_eq_of_lt hd] at hv; omega
      · rw [if_neg hz] at hv
        by_cases hh:x.val<2*t
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega : 4*t≤x.val+2*t),Nat.mod_eq_of_lt (by omega)] at hv; omega
    rcases hz with hz|hz
    · left; apply ZMod.val_injective; simpa using hz.trans ha.symm
    · right; apply ZMod.val_injective; simpa using hz.trans hb.symm
  · rintro (h|h) <;> rw [h] <;> push_cast
    · have e : ((4*t:ℕ):ZMod (4*t))=0 := ZMod.natCast_self _
      push_cast at e
      dsimp [d]; push_cast; linear_combination e
    · dsimp [d]; push_cast; ring

/-- Generic transfer from the cycle's already certified two-sector
label data. This does NOT use the old cycle UAM theorem as a premise. -/
theorem from_tags {G H:Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype H] [DecidableEq H] [AddCommGroup H]
    (ht:2≤t) (hbias:Odd t→7≤t) (hG:1<Fintype.card G) (hH:1<Fintype.card H)
    (hGb:Fintype.card G<2*t-2) (hHb:Fintype.card H<2*t-2) (hGo:Odd (Fintype.card G)) (hHo:Odd (Fintype.card H))
    (f:ZMod (4*t)→G×H) (hs:sound lam f) (href:∀ i,f (-i)=f i)
    (hsec:∀ i,if i.val%2=0 then (f i).2=0 else (f i).1=0)
    (hz:∀ i,f i=0↔lam i=0) (hsep:∀ i j,i.val%2=j.val%2→f i=f j→lam i=lam j)
    (hns:¬IsSquare (4*t+1)) (B0:ℝ) (hB0:0≤B0) : lateLaw (4*t) B0 := by
  classical
  have hodd : Odd (Fintype.card (G×H)) := by rw [Fintype.card_prod]; exact hGo.mul hHo
  obtain ⟨one,hhalf⟩ := odd_card_half hodd (f 0)
  let a : ZMod (4*t) := (t:ℕ)
  have hav : a.val=t := ZMod.val_natCast_of_lt (by omega)
  have hanv : (-a).val=3*t := by
    rw [val_neg_reflect,hav]; simp [CyclePilotReduction.reflectExponent,show t≠0 by omega]; omega
  let S : SectorPack (n:=4*t) (A:=G) (B:=H) := {
    f := f
    one := one
    a := a
    ha := by intro h; rw [h,ZMod.val_zero] at hav; omega
    han := by intro h; rw [h,hanv] at hav; omega
    hap := by rw [hav,hanv]; omega
    hhalf := hhalf
    hinj := odd_card_double hodd
    hs := hs
    href := href
    hEven := fun i hi=>by simpa [hi] using hsec i
    hOdd := fun i hi=>by simpa [hi] using hsec i
    hzero := fun i=>by rw [hz,zero_iff]; simp [a]
    hsep := fun i j hp heq h=>heq (hsep i j hp h) }
  apply from_pack_order (n:=4*t) (m:=2*t) (by ring) S (by omega) _ hG hH hGb hHb hns B0 hB0
  intro h
  have htodd:Odd t := by exact Nat.odd_iff.mpr (by change a.val%2≠0 at h; rw [hav] at h; omega)
  have hh:=hbias htodd
  omega

/-- All odd fourfold rim orders have nonsquare total order (modulo 8). -/
theorem fourfold_nonsquare (ht:Odd t) : ¬IsSquare (4*t+1) := by
  rintro ⟨a,ha⟩
  have hh : (4*t+1)%8=5 := by obtain ⟨k,hk⟩ := ht; omega
  have h : a*a%8=5 := by rw [← ha]; exact hh
  rw [Nat.mul_mod] at h
  have hb:a%8<8 := Nat.mod_lt _ (by decide)
  interval_cases (a%8) <;> norm_num at h

#print axioms from_tags
#print axioms fourfold_nonsquare
end WheelFourfoldPack
