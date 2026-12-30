import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag14 : ∀ j:ZMod 288,(vtag (s:=17) (f 14) j).val=tag 14 j.val := by decide +kernel
private theorem raw14 : ∀ d:ZMod 288,rawLag 288 17 (tag 14) d.val=lagTable 14 d := by decide +kernel
theorem tab14 (d:ZMod 288) : lagInt (s:=17) (f 14) d=lagTable 14 d := by
  rw [lag_raw (s:=17) (f 14) (tag 14) tag14]
  exact raw14 d
#print axioms tab14
end WheelSquareEvenSeed288Packed
