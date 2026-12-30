import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag8 : ∀ j:ZMod 288,(vtag (s:=17) (f 8) j).val=tag 8 j.val := by decide +kernel
private theorem raw8 : ∀ d:ZMod 288,rawLag 288 17 (tag 8) d.val=lagTable 8 d := by decide +kernel
theorem tab8 (d:ZMod 288) : lagInt (s:=17) (f 8) d=lagTable 8 d := by
  rw [lag_raw (s:=17) (f 8) (tag 8) tag8]
  exact raw8 d
#print axioms tab8
end WheelSquareEvenSeed288Packed
