import WheelSquareEvenSeed80Data
noncomputable section
namespace WheelSquareEvenSeed80
open scoped BigOperators
open Finset WheelSeedReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem tab6 : ∀ d:ZMod 80,lagInt (s:=9) (f 6) d=lagTable 6 d := by decide +kernel
#print axioms tab6
end WheelSquareEvenSeed80
