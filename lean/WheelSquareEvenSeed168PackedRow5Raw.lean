import WheelSquareEvenSeed168PackedTags
noncomputable section
namespace WheelSquareEvenSeed168Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag5 : ∀ j:ZMod 168,(vtag (s:=13) (f 5) j).val=tag 5 j.val := by decide +kernel
private theorem raw5 : ∀ d:ZMod 168,rawLag 168 13 (tag 5) d.val=lagTable 5 d := by decide +kernel
theorem tab5 (d:ZMod 168) : lagInt (s:=13) (f 5) d=lagTable 5 d := by
  rw [lag_raw (s:=13) (f 5) (tag 5) tag5]
  exact raw5 d
#print axioms tab5
end WheelSquareEvenSeed168Packed
