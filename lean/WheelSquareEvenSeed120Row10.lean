import WheelSquareEvenSeed120Data
noncomputable section
namespace WheelSquareEvenSeed120
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab10 : ∀ d:ZMod 120,lagInt (s:=11) (f 10) d=lagTable 10 d := by decide +kernel
#print axioms tab10
end WheelSquareEvenSeed120
