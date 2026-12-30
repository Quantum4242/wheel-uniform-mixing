import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag15 : ∀ j:ZMod 288,(vtag (s:=17) (f 15) j).val=tag 15 j.val := by decide +kernel
private theorem raw15 : ∀ d:ZMod 288,rawLag 288 17 (tag 15) d.val=lagTable 15 d := by decide +kernel
theorem tab15 (d:ZMod 288) : lagInt (s:=17) (f 15) d=lagTable 15 d := by
  rw [lag_raw (s:=17) (f 15) (tag 15) tag15]
  exact raw15 d
#print axioms tab15
end WheelSquareEvenSeed288Packed
