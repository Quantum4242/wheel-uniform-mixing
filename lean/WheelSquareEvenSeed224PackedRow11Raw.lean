import WheelSquareEvenSeed224PackedTags
noncomputable section
namespace WheelSquareEvenSeed224Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag11 : ∀ j:ZMod 224,(vtag (s:=15) (f 11) j).val=tag 11 j.val := by decide +kernel
private theorem raw11 : ∀ d:ZMod 224,rawLag 224 15 (tag 11) d.val=lagTable 11 d := by decide +kernel
theorem tab11 (d:ZMod 224) : lagInt (s:=15) (f 11) d=lagTable 11 d := by
  rw [lag_raw (s:=15) (f 11) (tag 11) tag11]
  exact raw11 d
#print axioms tab11
end WheelSquareEvenSeed224Packed
