import WheelSquareEvenSeed120Data
noncomputable section
namespace WheelSquareEvenSeed120
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab4 : ∀ d:ZMod 120,lagInt (s:=11) (f 4) d=lagTable 4 d := by decide +kernel
#print axioms tab4
end WheelSquareEvenSeed120
