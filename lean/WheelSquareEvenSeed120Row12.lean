import WheelSquareEvenSeed120Data
noncomputable section
namespace WheelSquareEvenSeed120
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab12 : ∀ d:ZMod 120,lagInt (s:=11) (f 12) d=lagTable 12 d := by decide +kernel
#print axioms tab12
end WheelSquareEvenSeed120
