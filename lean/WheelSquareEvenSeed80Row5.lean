import WheelSquareEvenSeed80Data
noncomputable section
namespace WheelSquareEvenSeed80
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab5 : ∀ d:ZMod 80,lagInt (s:=9) (f 5) d=lagTable 5 d := by decide +kernel
#print axioms tab5
end WheelSquareEvenSeed80
