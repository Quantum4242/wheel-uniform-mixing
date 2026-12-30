import WheelSquareEvenSeed168PackedData
noncomputable section
namespace WheelSquareEvenSeed168Packed
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab10 : ∀ d:ZMod 168,lagInt (s:=13) (f 10) d=lagTable 10 d := by decide +kernel
#print axioms tab10
end WheelSquareEvenSeed168Packed
