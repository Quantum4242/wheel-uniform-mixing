import WheelSquareEvenSeed168PackedTags
noncomputable section
namespace WheelSquareEvenSeed168Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag8 : ∀ j:ZMod 168,(vtag (s:=13) (f 8) j).val=tag 8 j.val := by decide +kernel
private theorem raw8 : ∀ d:ZMod 168,rawLag 168 13 (tag 8) d.val=lagTable 8 d := by decide +kernel
theorem tab8 (d:ZMod 168) : lagInt (s:=13) (f 8) d=lagTable 8 d := by
  rw [lag_raw (s:=13) (f 8) (tag 8) tag8]
  exact raw8 d
#print axioms tab8
end WheelSquareEvenSeed168Packed
