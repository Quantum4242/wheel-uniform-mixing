import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag13 : ∀ j:ZMod 288,(vtag (s:=17) (f 13) j).val=tag 13 j.val := by decide +kernel
private theorem raw13 : ∀ d:ZMod 288,rawLag 288 17 (tag 13) d.val=lagTable 13 d := by decide +kernel
theorem tab13 (d:ZMod 288) : lagInt (s:=17) (f 13) d=lagTable 13 d := by
  rw [lag_raw (s:=17) (f 13) (tag 13) tag13]
  exact raw13 d
#print axioms tab13
end WheelSquareEvenSeed288Packed
