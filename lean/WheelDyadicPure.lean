import WheelDyadicPack
import CyclePilotDyadicSound

noncomputable section
namespace WheelDyadicPure
open scoped BigOperators
open Finset WheelOddFamilies WheelDyadicPack WheelFourfoldPack CyclePilotDyadicLabels CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotFourier CyclePilotProjection
variable {b:ℕ} [NeZero (8*b)]
local notation "N" => (8*b)
local notation "M" => (2*b+1)

def sector (x:ZMod N) : ZMod M×ZMod M := if x.val%2=0 then ((label x).1,0) else (0,(label x).1)

theorem parity_reflect (x:ZMod N) : (-x).val%2=x.val%2 := by
  have hh := congrArg Prod.snd (label_reflect x)
  have h := congrArg ZMod.val hh
  change ((((-x).val%2:ℕ):ZMod 2)).val=(((x.val%2:ℕ):ZMod 2)).val at h
  simpa only [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide:0<2))] using h

theorem parity_half (x:ZMod N) : (x+((4*b:ℕ):ZMod N)).val%2=x.val%2 := by
  have hh := congrArg Prod.snd (label_half_shift x)
  have hn : ∀ z:ZMod 2,-z=z := by decide
  rw [Prod.snd_neg,hn] at hh
  have h := congrArg ZMod.val hh
  change ((((x+((4*b:ℕ):ZMod N)).val%2:ℕ):ZMod 2)).val=(((x.val%2:ℕ):ZMod 2)).val at h
  simpa only [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide:0<2))] using h

theorem refl (x:ZMod N) : sector (-x)=sector x := by rw [sector,sector,parity_reflect,label_reflect]
theorem half (x:ZMod N) : sector (x+((4*b:ℕ):ZMod N))= -sector x := by
  rw [sector,sector,parity_half,label_half_shift]
  split_ifs <;> simp

theorem sep (x y:ZMod N) (hp:x.val%2=y.val%2) (he:sector x=sector y) : lam x=lam y := by
  apply label_same_parity_eq x y hp
  by_cases h:x.val%2=0
  · have hh:=congrArg Prod.fst he
    simpa [sector,h,← hp] using hh
  · have hh:=congrArg Prod.snd he
    simpa [sector,h,← hp] using hh

theorem sector_zero (x:ZMod N) : sector x=0↔lam x=0 := by
  constructor
  · intro hx
    have h0:(label x).1=0 := by by_cases h:x.val%2=0 <;> simpa [sector,h,Prod.ext_iff] using hx
    have ho : ((signedOrdinal b x.val:ℤ):ZMod M)=0 := h0
    have hh : (M:ℤ)∣signedOrdinal b x.val := by
      have hh := (ZMod.intCast_eq_intCast_iff (signedOrdinal b x.val) 0 M).mp (by simpa using ho)
      simpa using Int.modEq_iff_dvd.mp hh.symm
    have hb:=ordinal_bound (b:=b) x.val
    have hz : signedOrdinal b x.val=0 := by
      apply Int.eq_zero_of_abs_lt_dvd hh
      rw [abs_lt]; constructor <;> omega
    have hr : ref b x.val=2*b := by dsimp [signedOrdinal] at hz; split_ifs at hz <;> omega
    have hp : x.val%2=0 := by have h:=ref_parity (b:=b) x.val (ZMod.val_lt x); rw [hr] at h; omega
    let y : ZMod N := (2*b:ℕ)
    have hb0:0<b := by have := NeZero.pos N; omega
    have hy:y.val=2*b := ZMod.val_natCast_of_lt (by omega)
    have hy0:(label y).1=0 := by
      change ((signedOrdinal b y.val:ℤ):ZMod M)=0
      rw [hy]
      have h : ref b (2*b)=2*b := by unfold ref; rw [min_eq_left (by omega)]
      simp [signedOrdinal,h]
    have hyz : lam y=0 := by
      have hdiv:2∣N := ⟨4*b,by ring⟩
      have hf := eigenvalue_fibre_sum 2 Nat.prime_two hdiv y
      rw [show (8*b:ℕ)/2=4*b by omega] at hf
      have hf' : eigenvalue y+eigenvalue (y+((4*b:ℕ):ZMod N))=0 := by simpa [Fin.sum_univ_two] using hf
      have he : y+((4*b:ℕ):ZMod N)= -y := by
        have hh : ((8*b:ℕ):ZMod N)=0 := ZMod.natCast_self _
        dsimp [y]; push_cast at hh ⊢; linear_combination hh
      rw [he] at hf'
      have h := congrArg Complex.re hf'
      change lam y+lam (-y)=0 at h
      rw [lam_neg] at h; linarith
    rw [← hyz]
    exact label_same_parity_eq x y (by rw [hp,hy]; omega) (h0.trans hy0.symm)
  · intro hz
    have he : eigenvalue x=0 := by rw [eigenvalue_real,hz]; simp
    have h0 := congrArg Prod.fst (dyadic_zero_label x he)
    simp [sector,h0]

theorem sector_sound (hp:∀ p:ℕ,Nat.Prime p→p∣N→p=2) : sound lam (sector (b:=b)) := by
  intro w hw
  have hN:1<N := by have := NeZero.pos N; omega
  have hc : ∑ j,(w j:ℂ)*eigenvalue j=0 := by simp_rw [eigenvalue_real]; unfold freq at hw; exact_mod_cast hw
  apply (real_relation_all_orders_iff hN sector).mpr _ w hc
  refine ⟨refl,?_,?_⟩
  · intro p hprime hd j
    have h:=hp p hprime hd
    subst p
    rw [show (8*b:ℕ)/2=4*b by omega]
    simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,zero_nsmul,add_zero,one_nsmul]
    rw [half (b:=b),add_neg_cancel]
  · intro j hj; apply (sector_zero j).mpr; simp [lam,hj]

theorem pure_core (hb:2≤b) (hp:∀ p:ℕ,Nat.Prime p→p∣N→p=2) (hns:¬IsSquare (N+1)) (B0:ℝ) (hB0:0≤B0) : lateLaw N B0 := by
  classical
  have hcard:Fintype.card (ZMod M)=M := ZMod.card _
  have hs:1<M∧M<2*(2*b)-1 := by omega
  have ho:Odd M := ⟨b,rfl⟩
  exact from_labels (n:=N) (t:=2*b) (by ring) (by omega) ⟨b,by ring⟩
    (G:=ZMod M) (H:=ZMod M) (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard])
    sector (sector_sound hp) refl (by intro i; by_cases h:i.val%2=0 <;> simp [sector,h]) sector_zero sep hns B0 hB0

#print axioms pure_core
end WheelDyadicPure
