import WheelSquareEvenSeed224PackedTags
noncomputable section
namespace WheelSquareEvenSeed224Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag9 : ∀ j:ZMod 224,(vtag (s:=15) (f 9) j).val=tag 9 j.val := by decide +kernel
private theorem raw9 : ∀ d:ZMod 224,rawLag 224 15 (tag 9) d.val=lagTable 9 d := by decide +kernel
theorem tab9 (d:ZMod 224) : lagInt (s:=15) (f 9) d=lagTable 9 d := by
  rw [lag_raw (s:=15) (f 9) (tag 9) tag9]
  exact raw9 d
#print axioms tab9
end WheelSquareEvenSeed224Packed
