import WheelSquareEvenSeed168PackedData
noncomputable section
namespace WheelSquareEvenSeed168Packed
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab14 : ∀ d:ZMod 168,lagInt (s:=13) (f 14) d=lagTable 14 d := by decide +kernel
#print axioms tab14
end WheelSquareEvenSeed168Packed
