import WheelSquareEvenSeed288PackedTags
noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelRawLag
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem tag12 : ∀ j:ZMod 288,(vtag (s:=17) (f 12) j).val=tag 12 j.val := by decide +kernel
private theorem raw12 : ∀ d:ZMod 288,rawLag 288 17 (tag 12) d.val=lagTable 12 d := by decide +kernel
theorem tab12 (d:ZMod 288) : lagInt (s:=17) (f 12) d=lagTable 12 d := by
  rw [lag_raw (s:=17) (f 12) (tag 12) tag12]
  exact raw12 d
#print axioms tab12
end WheelSquareEvenSeed288Packed
