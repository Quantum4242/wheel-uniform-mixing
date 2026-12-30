import WheelSquareEvenSeed168PackedTags
noncomputable section
namespace WheelSquareEvenSeed168Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag15 : ∀ j:ZMod 168,(vtag (s:=13) (f 15) j).val=tag 15 j.val := by decide +kernel
private theorem raw15 : ∀ d:ZMod 168,rawLag 168 13 (tag 15) d.val=lagTable 15 d := by decide +kernel
theorem tab15 (d:ZMod 168) : lagInt (s:=13) (f 15) d=lagTable 15 d := by
  rw [lag_raw (s:=13) (f 15) (tag 15) tag15]
  exact raw15 d
#print axioms tab15
end WheelSquareEvenSeed168Packed
