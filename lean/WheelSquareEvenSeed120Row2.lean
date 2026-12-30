import WheelSquareEvenSeed120Data
noncomputable section
namespace WheelSquareEvenSeed120
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab2 : ∀ d:ZMod 120,lagInt (s:=11) (f 2) d=lagTable 2 d := by decide +kernel
#print axioms tab2
end WheelSquareEvenSeed120
