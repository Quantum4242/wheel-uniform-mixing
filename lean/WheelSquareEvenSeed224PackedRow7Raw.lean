import WheelSquareEvenSeed224PackedTags
noncomputable section
namespace WheelSquareEvenSeed224Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag7 : ∀ j:ZMod 224,(vtag (s:=15) (f 7) j).val=tag 7 j.val := by decide +kernel
private theorem raw7 : ∀ d:ZMod 224,rawLag 224 15 (tag 7) d.val=lagTable 7 d := by decide +kernel
theorem tab7 (d:ZMod 224) : lagInt (s:=15) (f 7) d=lagTable 7 d := by
  rw [lag_raw (s:=15) (f 7) (tag 7) tag7]
  exact raw7 d
#print axioms tab7
end WheelSquareEvenSeed224Packed
