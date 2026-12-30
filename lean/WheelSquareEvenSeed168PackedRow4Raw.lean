import WheelSquareEvenSeed168PackedTags
noncomputable section
namespace WheelSquareEvenSeed168Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag4 : ∀ j:ZMod 168,(vtag (s:=13) (f 4) j).val=tag 4 j.val := by decide +kernel
private theorem raw4 : ∀ d:ZMod 168,rawLag 168 13 (tag 4) d.val=lagTable 4 d := by decide +kernel
theorem tab4 (d:ZMod 168) : lagInt (s:=13) (f 4) d=lagTable 4 d := by
  rw [lag_raw (s:=13) (f 4) (tag 4) tag4]
  exact raw4 d
#print axioms tab4
end WheelSquareEvenSeed168Packed
