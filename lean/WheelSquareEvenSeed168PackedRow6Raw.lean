import WheelSquareEvenSeed168PackedTags
noncomputable section
namespace WheelSquareEvenSeed168Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag6 : ∀ j:ZMod 168,(vtag (s:=13) (f 6) j).val=tag 6 j.val := by decide +kernel
private theorem raw6 : ∀ d:ZMod 168,rawLag 168 13 (tag 6) d.val=lagTable 6 d := by decide +kernel
theorem tab6 (d:ZMod 168) : lagInt (s:=13) (f 6) d=lagTable 6 d := by
  rw [lag_raw (s:=13) (f 6) (tag 6) tag6]
  exact raw6 d
#print axioms tab6
end WheelSquareEvenSeed168Packed
