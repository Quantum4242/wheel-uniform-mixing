import WheelSquareEvenSeed168PackedTags
noncomputable section
namespace WheelSquareEvenSeed168Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag3 : ∀ j:ZMod 168,(vtag (s:=13) (f 3) j).val=tag 3 j.val := by decide +kernel
private theorem raw3 : ∀ d:ZMod 168,rawLag 168 13 (tag 3) d.val=lagTable 3 d := by decide +kernel
theorem tab3 (d:ZMod 168) : lagInt (s:=13) (f 3) d=lagTable 3 d := by
  rw [lag_raw (s:=13) (f 3) (tag 3) tag3]
  exact raw3 d
#print axioms tab3
end WheelSquareEvenSeed168Packed
