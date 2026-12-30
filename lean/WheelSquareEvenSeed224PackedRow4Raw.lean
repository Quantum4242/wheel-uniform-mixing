import WheelSquareEvenSeed224PackedTags
noncomputable section
namespace WheelSquareEvenSeed224Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag4 : ∀ j:ZMod 224,(vtag (s:=15) (f 4) j).val=tag 4 j.val := by decide +kernel
private theorem raw4 : ∀ d:ZMod 224,rawLag 224 15 (tag 4) d.val=lagTable 4 d := by decide +kernel
theorem tab4 (d:ZMod 224) : lagInt (s:=15) (f 4) d=lagTable 4 d := by
  rw [lag_raw (s:=15) (f 4) (tag 4) tag4]
  exact raw4 d
#print axioms tab4
end WheelSquareEvenSeed224Packed
