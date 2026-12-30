import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag7 : ∀ j:ZMod 288,(vtag (s:=17) (f 7) j).val=tag 7 j.val := by decide +kernel
private theorem raw7 : ∀ d:ZMod 288,rawLag 288 17 (tag 7) d.val=lagTable 7 d := by decide +kernel
theorem tab7 (d:ZMod 288) : lagInt (s:=17) (f 7) d=lagTable 7 d := by
  rw [lag_raw (s:=17) (f 7) (tag 7) tag7]
  exact raw7 d
#print axioms tab7
end WheelSquareEvenSeed288Packed
