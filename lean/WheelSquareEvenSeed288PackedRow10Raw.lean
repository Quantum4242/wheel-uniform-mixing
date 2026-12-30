import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag10 : ∀ j:ZMod 288,(vtag (s:=17) (f 10) j).val=tag 10 j.val := by decide +kernel
private theorem raw10 : ∀ d:ZMod 288,rawLag 288 17 (tag 10) d.val=lagTable 10 d := by decide +kernel
theorem tab10 (d:ZMod 288) : lagInt (s:=17) (f 10) d=lagTable 10 d := by
  rw [lag_raw (s:=17) (f 10) (tag 10) tag10]
  exact raw10 d
#print axioms tab10
end WheelSquareEvenSeed288Packed
