import WheelSquareEvenSeed224PackedTags
noncomputable section
namespace WheelSquareEvenSeed224Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag1 : ∀ j:ZMod 224,(vtag (s:=15) (f 1) j).val=tag 1 j.val := by decide +kernel
private theorem raw1 : ∀ d:ZMod 224,rawLag 224 15 (tag 1) d.val=lagTable 1 d := by decide +kernel
theorem tab1 (d:ZMod 224) : lagInt (s:=15) (f 1) d=lagTable 1 d := by
  rw [lag_raw (s:=15) (f 1) (tag 1) tag1]
  exact raw1 d
#print axioms tab1
end WheelSquareEvenSeed224Packed
