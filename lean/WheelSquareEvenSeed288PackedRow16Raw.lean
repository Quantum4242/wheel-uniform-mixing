import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag16 : ∀ j:ZMod 288,(vtag (s:=17) (f 16) j).val=tag 16 j.val := by decide +kernel
private theorem raw16 : ∀ d:ZMod 288,rawLag 288 17 (tag 16) d.val=lagTable 16 d := by decide +kernel
theorem tab16 (d:ZMod 288) : lagInt (s:=17) (f 16) d=lagTable 16 d := by
  rw [lag_raw (s:=17) (f 16) (tag 16) tag16]
  exact raw16 d
#print axioms tab16
end WheelSquareEvenSeed288Packed
