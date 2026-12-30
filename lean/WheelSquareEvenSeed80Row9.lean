import WheelSquareEvenSeed80Data
noncomputable section
namespace WheelSquareEvenSeed80
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab9 : ∀ d:ZMod 80,lagInt (s:=9) (f 9) d=lagTable 9 d := by decide +kernel
#print axioms tab9
end WheelSquareEvenSeed80
