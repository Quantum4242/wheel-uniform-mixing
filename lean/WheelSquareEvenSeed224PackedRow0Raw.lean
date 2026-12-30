import WheelSquareEvenSeed224PackedTags
noncomputable section
namespace WheelSquareEvenSeed224Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag0 : ∀ j:ZMod 224,(vtag (s:=15) (f 0) j).val=tag 0 j.val := by decide +kernel
private theorem raw0 : ∀ d:ZMod 224,rawLag 224 15 (tag 0) d.val=lagTable 0 d := by decide +kernel
theorem tab0 (d:ZMod 224) : lagInt (s:=15) (f 0) d=lagTable 0 d := by
  rw [lag_raw (s:=15) (f 0) (tag 0) tag0]
  exact raw0 d
#print axioms tab0
end WheelSquareEvenSeed224Packed
