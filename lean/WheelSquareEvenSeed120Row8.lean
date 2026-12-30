import WheelSquareEvenSeed120Data
noncomputable section
namespace WheelSquareEvenSeed120
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab8 : ∀ d:ZMod 120,lagInt (s:=11) (f 8) d=lagTable 8 d := by decide +kernel
#print axioms tab8
end WheelSquareEvenSeed120
