import WheelSquareDyadicData
import CyclePilotDyadicMixedQ7
import CyclePilotSixteenPhysical

noncomputable section
namespace WheelSquareDyadicMixedRoot
open scoped BigOperators
open Finset WheelOddFamilies WheelSquareDyadicData CyclePilotCompactEightfold CyclePilotRadical CyclePilotDyadicMixedMask CyclePilotDyadicMixedRegular CyclePilotResidueBlock
variable {M N:ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {F S:Type} [AddCommGroup F] [AddCommGroup S] [Fintype F] [Fintype S] [DecidableEq F] [DecidableEq S]

/-- One compact root yields every nonsquare dyadic family with factor
8 or at least 32; carry the same root through all odd exponents. -/
theorem compact_root (a:ℕ) (ha:a=0∨2≤a) (R:RootData N F S)
    (hN:3≤N) (hoN:Odd N) (hsq:Squarefree N) (hoM:Odd M)
    (hc:∀ p:ℕ,Nat.Prime p→p∣M*N→p∣N) (hF:Fintype.card F=N) (hS:Fintype.card S=N)
    (hns:Case (8*2^a*(M*N))) (B0:ℝ) (hB0:0≤B0) : lateLaw (8*2^a*(M*N)) B0 := by
  classical
  let m := M*N
  have hm:3≤m := hN.trans (Nat.le_mul_of_pos_left N (NeZero.pos M))
  let E := (F×ZMod 3)×ZMod M
  let O := (S×ZMod M)×ZMod 3
  let R' : RowData m E O := lift (M:=M) R hoN hsq hoM hc
  have hE:Fintype.card E=3*m := by simp [E,hF,Fintype.card_prod,ZMod.card,m]; ring
  have hO:Fintype.card O=3*m := by simp [O,hS,Fintype.card_prod,ZMod.card,m]; ring
  have hp:Odd (3*m) := (by decide:Odd 3).mul (hoM.mul hoN)
  by_cases h0:a=0
  · subst a
    have hs :1<3*m ∧ 3*m<4*2^0*m-1 := by norm_num; omega
    exact packed_mixed (a:=0) (hoM.mul hoN) (CyclePilotCompactEightfold.pack R') (by rw [hE]; exact hs.1) (by rw [hE,hO]) (by rw [hE]; norm_num; omega) (by rwa [hE]) hns B0 hB0
  · have ha2:2≤a := ha.resolve_left h0
    let t := 2^a
    let RR := t+1
    have ht4:4≤t := by have hh:=Nat.pow_le_pow_right (by decide:0<2) ha2; norm_num at hh; exact hh
    have ht:0<t := by omega
    have hoR:Odd RR := by
      obtain ⟨b,hb⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
      dsimp [RR,t]; rw [hb,pow_succ]; exact ⟨2^b,by ring⟩
    let V : RegularData m E := liftRegular (M:=M) R hoN hsq hoM hc
    let W : Mask m RR := allMask (hoM.mul hoN) hoR
    let P : CyclePilotDyadicMixedPhysical.Pack a m (E×ZMod RR) (O×ZMod RR) := CyclePilotDyadicMixedLargePack.pack (a:=a) R' V W hoR ht
    have hGE:Fintype.card (E×ZMod RR)=3*m*RR := by simp [Fintype.card_prod,ZMod.card,hE]
    have hGO:Fintype.card (O×ZMod RR)=3*m*RR := by simp [Fintype.card_prod,ZMod.card,hO]
    have hsize:1<3*m*RR ∧ 3*m*RR<4*t*m-1 := by
      have hm':3*m≤3*m*RR := Nat.le_mul_of_pos_right _ (by dsimp [RR]; omega)
      have hmul:=Nat.mul_le_mul_right m (show 3*RR+1≤4*t by dsimp [RR]; omega)
      rw [show (3*RR+1)*m=3*m*RR+m by ring] at hmul
      omega
    have hodd:Odd (3*m*RR) := hp.mul hoR
    have hbudget : 16*Fintype.card (E×ZMod RR)≤15*(4*t*m) := by
      rw [hGE]
      have hh:=Nat.mul_le_mul_right m (show 48*RR≤60*t by omega)
      convert hh using 1 <;> ring
    exact packed_mixed (hoM.mul hoN) P (by rw [hGE]; exact hsize.1) (by rw [hGE,hGO]) hbudget (by rwa [hGE]) hns B0 hB0

#print axioms compact_root
end WheelSquareDyadicMixedRoot
