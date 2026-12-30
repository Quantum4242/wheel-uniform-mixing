import WheelDyadicPack
import CyclePilotDyadicMixedPhysicalUAM

noncomputable section
namespace WheelDyadicMixedPack
open scoped BigOperators
open Finset WheelOddFamilies WheelDyadicPack CyclePilotDyadicMixedPhysical
variable {a m:ℕ} [NeZero m] {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
local notation "tt" => (2^a)
local notation "N" => (8*tt*m)
local notation "L" => (4*tt*m)

theorem packed (ho:Odd m) (B:Pack a m G H)
    (hG:1<Fintype.card G ∧ Fintype.card G<L-1) (hH:1<Fintype.card H ∧ Fintype.card H<L-1)
    (hGo:Odd (Fintype.card G)) (hHo:Odd (Fintype.card H))
    (hns:¬IsSquare (N+1)) (B0:ℝ) (hB0:0≤B0) : lateLaw N B0 := by
  have ht:0<tt := by positivity
  have hm:0<m := NeZero.pos _
  exact from_labels (n:=N) (t:=2*tt*m) (by ring) (by nlinarith) ⟨tt*m,by ring⟩
    (by simpa only [show 2*(2*tt*m)=L by ring] using hG) (by simpa only [show 2*(2*tt*m)=L by ring] using hH) hGo hHo
    (label ho B) (label_sound ho B) (label_reflect ho B) (label_sector ho B) (label_zero_iff ho B) (label_same_parity ho B) hns B0 hB0

#print axioms packed
end WheelDyadicMixedPack
