import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag17 : ∀ j:ZMod 288,(vtag (s:=17) (f 17) j).val=tag 17 j.val := by decide +kernel
private theorem raw17 : ∀ d:ZMod 288,rawLag 288 17 (tag 17) d.val=lagTable 17 d := by decide +kernel
theorem tab17 (d:ZMod 288) : lagInt (s:=17) (f 17) d=lagTable 17 d := by
  rw [lag_raw (s:=17) (f 17) (tag 17) tag17]
  exact raw17 d
#print axioms tab17
end WheelSquareEvenSeed288Packed
