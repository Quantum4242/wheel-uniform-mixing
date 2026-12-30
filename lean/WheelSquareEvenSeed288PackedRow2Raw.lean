import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag2 : ∀ j:ZMod 288,(vtag (s:=17) (f 2) j).val=tag 2 j.val := by decide +kernel
private theorem raw2 : ∀ d:ZMod 288,rawLag 288 17 (tag 2) d.val=lagTable 2 d := by decide +kernel
theorem tab2 (d:ZMod 288) : lagInt (s:=17) (f 2) d=lagTable 2 d := by
  rw [lag_raw (s:=17) (f 2) (tag 2) tag2]
  exact raw2 d
#print axioms tab2
end WheelSquareEvenSeed288Packed
