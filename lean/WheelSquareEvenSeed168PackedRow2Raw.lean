import WheelSquareEvenSeed168PackedTags
noncomputable section
namespace WheelSquareEvenSeed168Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag2 : ∀ j:ZMod 168,(vtag (s:=13) (f 2) j).val=tag 2 j.val := by decide +kernel
private theorem raw2 : ∀ d:ZMod 168,rawLag 168 13 (tag 2) d.val=lagTable 2 d := by decide +kernel
theorem tab2 (d:ZMod 168) : lagInt (s:=13) (f 2) d=lagTable 2 d := by
  rw [lag_raw (s:=13) (f 2) (tag 2) tag2]
  exact raw2 d
#print axioms tab2
end WheelSquareEvenSeed168Packed
