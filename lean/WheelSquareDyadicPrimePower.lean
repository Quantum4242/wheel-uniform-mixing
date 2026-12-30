import WheelSquareDyadicData
import CyclePilotDyadicAll

noncomputable section
namespace WheelSquareDyadicPrimePower
open scoped BigOperators
open Finset WheelOddFamilies WheelSquareDyadicData CyclePilotEightfoldSmall CyclePilotFourfoldPowerTags
variable {a h k:ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "mp" => (q*p)
local notation "A" => (Fin k→ZMod p)

theorem eightfold_top {B:Type} [AddCommGroup B] [Fintype B] [DecidableEq B]
    (T:Top h B) (hp:Nat.Prime p) (hB:Fintype.card B=3*p)
    (hns:Case (8*mp)) (B0:ℝ) (hB0:0≤B0) : lateLaw (8*mp) B0 := by
  classical
  have hp3:3≤p := by have := hp.two_le; omega
  have hm:3≤mp := hp3.trans (Nat.le_mul_of_pos_left _ q_pos)
  let D := pack (k:=k) T hp3
  let G := A×B
  let H := (A×ZMod p)×ZMod 3
  have hA:Fintype.card A=q := by simp [ZMod.card]
  have hG:Fintype.card G=3*mp := by simp [G,hA,hB,Fintype.card_prod]; ring
  have hH:Fintype.card H=3*mp := by simp [H,hA,Fintype.card_prod,ZMod.card]; ring
  have ho:Odd (3*mp) := (by decide:Odd 3).mul m_odd
  exact from_labels (n:=8*mp) (t:=2*mp) (by ring) (by omega) ⟨mp,by ring⟩
    (G:=G) (H:=H) (by rw [hG]; omega) (by rw [hG,hH]) (by rw [hG]; omega) (by rwa [hG])
    (CyclePilotEightfoldGeneric.label D) (CyclePilotEightfoldGeneric.label_sound D hp)
    (CyclePilotEightfoldGeneric.label_reflect D) (CyclePilotEightfoldGeneric.label_sector D)
    (CyclePilotEightfoldGeneric.label_zero_iff D) (CyclePilotEightfoldGeneric.label_same_parity D) hns B0 hB0

theorem eightfold (hp:Nat.Prime p) (hns:Case (8*mp)) (B0:ℝ) (hB0:0≤B0) : lateLaw (8*mp) B0 := by
  by_cases hh:h=1
  · subst h; exact eightfold_top (k:=k) CyclePilotEightfoldTernary.top hp (by simp [ZMod.card]) hns B0 hB0
  · have h2:2≤h := by have := hp.two_le; omega
    exact eightfold_top (k:=k) (CyclePilotEightfoldNarrow.top hp h2) hp (by simp [ZMod.card,Fintype.card_prod,Nat.mul_comm]) hns B0 hB0

theorem sixteenfold (hp:Nat.Prime p) (hns:Case (16*mp)) (B0:ℝ) (hB0:0≤B0) : lateLaw (16*mp) B0 := by
  classical
  have hp3:3≤p := by have := hp.two_le; omega
  have hm:3≤mp := hp3.trans (Nat.le_mul_of_pos_left _ q_pos)
  let G := A×(ZMod p×ZMod 7)
  let D := CyclePilotSixteenUAM.packed (k:=k) (CyclePilotSixteenTop.top7 hp) hp3
  have hG:Fintype.card G=7*mp := by simp [G,Fintype.card_prod,ZMod.card]; ring
  have ho:Odd (7*mp) := (by decide:Odd 7).mul m_odd
  have hs:1<Fintype.card G ∧ Fintype.card G<4*2^1*mp-1 := by rw [hG]; norm_num; omega
  exact packed_prime (a:=1) D hp hs.1 rfl (by rw [hG]; norm_num; omega) (by rwa [hG]) (by simpa using hns) B0 hB0

open CyclePilotDyadicMarkers
local notation "tt" => (2^a)
local notation "RR" => (tt+1)
local notation "NN" => (8*tt*mp)

theorem large_top {B:Type} [AddCommGroup B] [Fintype B] [DecidableEq B]
    (T:Top h B) (hp:Nat.Prime p) (ha:2≤a) (hn:∀ a b,T.U a≠ -T.U b) (hB:Fintype.card B=3*p)
    (hns:Case NN) (B0:ℝ) (hB0:0≤B0) : lateLaw NN B0 := by
  classical
  have hp3:3≤p := by have := hp.two_le; omega
  have hq:0<q := q_pos
  have hm:3≤mp := hp3.trans (Nat.le_mul_of_pos_left _ hq)
  have ht4:4≤tt := by have hh:=Nat.pow_le_pow_right (by decide:0<2) ha; norm_num at hh; exact hh
  have ht:0<tt := by omega
  have ho:Odd RR := by
    obtain ⟨b,hb⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
    rw [hb,pow_succ]; exact ⟨2^b,by ring⟩
  let D := CyclePilotDyadicLargePack.pack (a:=a) (k:=k) T ho ht hp3 hn
  let G := (A×B)×ZMod RR
  let H := ((A×ZMod p)×ZMod 3)×ZMod RR
  have hA:Fintype.card A=q := by simp [ZMod.card]
  have hG:Fintype.card G=3*mp*RR := by simp [G,hA,hB,Fintype.card_prod,ZMod.card]; ring
  have hH:Fintype.card H=3*mp*RR := by simp [H,hA,Fintype.card_prod,ZMod.card]; ring
  have hsize:1<3*mp*RR ∧ 3*mp*RR<4*tt*mp-1 := by
    have hm':3*mp≤3*mp*RR := Nat.le_mul_of_pos_right _ (by omega)
    have hmul:=Nat.mul_le_mul_right mp (show 3*RR+1≤4*tt by omega)
    rw [show (3*RR+1)*mp=3*mp*RR+mp by ring] at hmul
    omega
  have hodd:Odd (3*mp*RR) := ((by decide:Odd 3).mul m_odd).mul ho
  have hbudget : 16*Fintype.card G≤15*(4*tt*mp) := by
    rw [hG]
    have hh:=Nat.mul_le_mul_right mp (show 48*RR≤60*tt by omega)
    convert hh using 1 <;> ring
  exact packed_prime D hp (by rw [hG]; exact hsize.1) (by rw [hG,hH]) hbudget (by rwa [hG]) hns B0 hB0

theorem large (hp:Nat.Prime p) (ha:2≤a) (hns:Case NN) (B0:ℝ) (hB0:0≤B0) : lateLaw NN B0 := by
  by_cases hh:h=1
  · subst h
    exact large_top (k:=k) CyclePilotEightfoldTernary.top hp ha ternary_U_ne_neg (by simp [ZMod.card]) hns B0 hB0
  · have h2:2≤h := by have := hp.two_le; omega
    exact large_top (k:=k) (CyclePilotEightfoldNarrow.top hp h2) hp ha (narrow_U_ne_neg hp h2) (by simp [Fintype.card_prod,ZMod.card,Nat.mul_comm]) hns B0 hB0

theorem prime_power (hp:Nat.Prime p) (hns:Case NN) (B0:ℝ) (hB0:0≤B0) : lateLaw NN B0 := by
  by_cases hh:a=0
  · subst a; exact eightfold hp (by simpa using hns) B0 hB0
  by_cases hh':a=1
  · subst a; exact sixteenfold hp (by simpa using hns) B0 hB0
  exact large hp (by omega) hns B0 hB0

#print axioms prime_power
end WheelSquareDyadicPrimePower
